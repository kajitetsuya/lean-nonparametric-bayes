/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.LocalTilt
public import NonparametricBayes.Testing.CountableTests

/-! # Countable one-sided likelihood covers
Han, arXiv:1704.07513v3, Assumptions A–B, PDF pp. 5–7. Use cell-specific center laws,
thresholds, and tilt parameters. Indexing by models, distance shells,
and net points at once avoids any linear order requirement.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

open Hellinger

variable {X Θ I : Type*} [MeasurableSpace X] [Countable I] {P : Measure X}
    [IsProbabilityMeasure P] {K : Θ → Measure X} [∀ θ, IsProbabilityMeasure (K θ)]
    {A : Set Θ} {b : ℝ}

def TiltCell (P : Measure X) (K : Θ → Measure X) (U : Set Θ) (a b : ℝ) :=
  ∃ (Q : Measure X) (_ : IsProbabilityMeasure Q) (s h : ℝ),
    P ≪ Q ∧ 0 < s ∧ LogTilt Q P (-s) (-(s*a+(h+b))) ∧
      ∀ θ ∈ U, ∃ r : ℝ, 0 < r ∧ LogTilt (K θ) Q r (r*h-b)

theorem testable_tsum_layerDecay (U : I → Set Θ) (a : I → ℝ)
    (hc : ∀ θ ∈ A, ∃ i, θ ∈ U i)
    (ht : ∀ i, TiltCell P K (U i) (a i) b) :
    Testable P K A (∑' i, layerDecay (a i)) (2*layerDecay b) := by
  have ho (i) : Testable P K (U i) (layerDecay (a i)) (2*layerDecay b) := by
    obtain ⟨Q,hQ,s,h,hp,hs,h₁,h₂⟩ := ht i
    exact testable_layerDecay hp hs h₁ h₂
  obtain ⟨φ,hm,hu,hα,hβ⟩ := exists_simultaneous_tests ho
  refine ⟨φ,hm,hu,hα,fun θ hθ => ?_⟩
  obtain ⟨i,hi⟩ := hc θ hθ
  exact hβ i θ hi

theorem testable_card_mul_layerDecay {F : Finset Θ} {d : Θ → Θ → ℝ} {r a : ℝ}
    (hc : ∀ θ ∈ A, ∃ z ∈ F, d z θ ≤ r)
    (ht : ∀ z ∈ F, TiltCell P K {θ | θ ∈ A ∧ d z θ ≤ r} a b) :
    Testable P K A (F.card*layerDecay a) (2*layerDecay b) := by
  let U (z : ↥F) := {θ | θ ∈ A ∧ d z.val θ ≤ r}
  have hu (θ) (hθ : θ ∈ A) : ∃ z, θ ∈ U z := by
    obtain ⟨z,hz,hd⟩ := hc _ hθ
    exact ⟨⟨z,hz⟩,hθ,hd⟩
  have he := testable_tsum_layerDecay U (fun _ => a) hu (fun z => ht z.val z.property)
  simpa [tsum_fintype] using he

omit [IsProbabilityMeasure P] [∀ θ, IsProbabilityMeasure (K θ)] in
theorem gaussian_tilt_cell {Q : Measure X} [IsProbabilityMeasure Q] {s r a h : ℝ}
    (hp : P ≪ Q) (hq : Q ≪ P) (hs : 0 < s) (hr : 0 < r)
    {u v : ℝ} (hk : s*a+(h+b)+v ≤ s*u)
    (hg : (∫⁻ x, ENNReal.ofReal (exp (-s*(llr Q P x-u))) ∂Q) ≤ ENNReal.ofReal (exp v))
    (hc : ∀ θ ∈ A, K θ ≪ Q ∧ ∃ k w : ℝ, r*k+w ≤ r*h-b ∧
      (∫⁻ x, ENNReal.ofReal (exp (r*(llr (K θ) Q x-k))) ∂K θ) ≤ ENNReal.ofReal (exp w)) :
    TiltCell P K A a b := by
  refine ⟨Q,inferInstance,s,h,hp,hs,logTilt_centered hq hg (by linarith),?_⟩
  intro θ hθ
  obtain ⟨ha,k,w,he,hm⟩ := hc θ hθ
  exact ⟨r,hr,logTilt_centered ha hm he⟩

end NonparametricBayes
