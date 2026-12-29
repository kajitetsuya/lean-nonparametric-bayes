/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveBands

/-! # From model-wise entropy and mass comparisons to layer tests
GV (2017), Theorem 10.3, pp. 273–276. The loss, the comparison
distance, and the geometry of external centers may differ. The
cover radius and the available testing radius must agree up
to the recentering factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X I Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {K : Kernel Θ X} {prior : Measure Θ}

/-- K and L here are exponents on the scale of the whole experiment.
For iid data the numerical constants in the book are multiplied by n. -/
def ModelCovers (P : Measure X) (Q : Θ → Measure X) (prior : Measure Θ)
    (A W : Set Θ) (ν : I → Measure Θ) (B S : I → Set Θ)
    (d : Θ → ℝ) (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ)
    (w m E K L ξ : I → ℝ) (t r : ℝ) : Prop :=
  prior = Measure.sum ν ∧ Measurable d ∧ (∀ i, MeasurableSet (S i)) ∧
  (∀ i, MeasurableSet (B i)) ∧
  (∀ i, ∀ θ ∈ A, θ ∉ B i → θ ∈ S i ∧ w i ≤ d θ) ∧
  (∀ i, 0 < w i) ∧ (∀ i, 0 < m i) ∧ (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal (exp t) ∧
  (∀ i, 0 ≤ E i ∧ 0 ≤ L i ∧ E i+t+2*r ≤ K i*(w i)^2 ∧
    3*t+2*r ≤ (K i-2*L i)*(w i)^2) ∧
  (∀ i, ∀ v ≥ w i, ν i {z | z ∈ S i ∧ d z ≤ v} ≤
    prior W * ENNReal.ofReal ((m i)^2*exp (L i*v^2))) ∧
  (∀ i, ∀ y, ∀ x ∈ S i, ∀ z ∈ S i, e x z ≤ u y x + u y z) ∧
  (∀ i, ∀ v ≥ w i, ∃ F : Finset Y, (F.card:ℝ) ≤ exp (E i) ∧
    StrictNet {z | z ∈ S i ∧ d z ≤ (4/3)*v} u (ξ i*v/2) F) ∧
  ∀ i, ∀ v ≥ w i, ∀ x ∈ S i, v ≤ d x →
    Testable P Q {z | z ∈ S i ∧ e x z < ξ i*v}
      (ENNReal.ofReal (m i*exp (-K i*v^2)))
      (ENNReal.ofReal ((m i)⁻¹*exp (-K i*v^2)))

theorem ModelCovers.adaptiveLayers_modelBand {A W : Set Θ} {ν : I → Measure Θ} {B S : I → Set Θ}
    {d : Θ → ℝ} {e : Θ → Θ → ℝ} {u : Y → Θ → ℝ}
    {w m E T L ξ : I → ℝ} {t r : ℝ}
    (h : ModelCovers P K prior A W ν B S d e u w m E T L ξ t r) :
    AdaptiveLayers P K prior A W ν B (fun i => modelBand (S i) d (w i)) m E
      (fun i => T i*(w i)^2) (fun i => L i*(w i)^2) t r := by
  obtain ⟨hprior,hd,hS,hB,hcover,hw,hm,hs,hE,hp,htri,hnet,ht⟩ := h
  refine ⟨hprior,hB,fun i => measurableSet_modelBand (hS i) hd (w i),?_,hm,hs,?_,?_,?_⟩
  · intro i θ hθ
    by_cases hh : θ ∈ B i
    · exact Or.inl hh
    obtain ⟨h₁,h₂⟩ := hcover i θ hθ hh
    exact Or.inr (mem_iUnion.mpr (modelBand_exists (hw i) h₁ h₂))
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hE i
    exact ⟨h₁,mul_nonneg h₂ (sq_nonneg _),h₃,by linarith⟩
  · intro i j
    have h₀ := le_mul_of_one_le_right (hw i).le (one_le_stepFactor (j+1))
    refine (measure_mono (show
      modelBand (S i) d (w i) j ⊆ {z | z ∈ S i ∧ d z ≤ w i*stepFactor (j+1)} from
        fun z hz => ⟨hz.1,hz.2.2.le⟩)).trans ?_
    have hv := hp i _ h₀
    simp only [mul_pow,mul_assoc] at hv ⊢
    exact hv
  intro i j
  have htest := exists_modelBand_test (d := d) (S := S i) (P := P) (Q := K)
    (α := fun v => ENNReal.ofReal (m i*exp (-T i*v^2)))
    (β := fun v => ENNReal.ofReal ((m i)⁻¹*exp (-T i*v^2)))
    (hw i) e u (htri i) (hnet i) (ht i) j
  simpa only [mul_pow,neg_mul,mul_assoc] using htest

end NonparametricBayes
