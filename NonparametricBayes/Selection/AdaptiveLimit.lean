/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveIID

/-! # Adaptive expected contraction with sieve residuals
GV (2017), Theorem 10.3 and Remark 10.4, pp. 274–276.
The parameter spaces, index sets, loss functions, and comparison
geometry may all vary with n. Only eventual assumptions enter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem tendsto_adaptive_iid {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P]
    {Θ I Y : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin n → X)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {q : ∀ n, Kernel (Θ n) X} [∀ n, IsMarkovKernel (q n)]
    {K : ∀ n, Kernel (Θ n) (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → X) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    (hK : ∀ n θ, K n θ = sampleLaw (q n θ) n)
    {A W : ∀ n, Set (Θ n)} (hA : ∀ n, MeasurableSet (A n))
    {ν : ∀ n, I n → Measure (Θ n)} {B : ∀ n, I n → Set (Θ n)}
    {v r : ℕ → ℝ} (ht : Tendsto (fun n : ℕ => n*v n) atTop atTop)
    (hr : Tendsto r atTop atTop)
    (hb : Tendsto (fun n => (witnessBudget (n*v n) (prior n (W n)))⁻¹ *
      ∑' i, ν n i (B n i)) atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, 0 ≤ v n ∧ MeasurableSet (W n) ∧ 0 < prior n (W n) ∧
      ∀ θ ∈ W n, kl P (q n θ) ≤ ENNReal.ofReal (v n) ∧
        logMoment P (q n θ) 2 ≤ ENNReal.ofReal (v n))
    (hm : ∀ᶠ n in atTop, ∃ (S : I n → Set (Θ n)) (d : Θ n → ℝ)
      (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (w m E T L ξ : I n → ℝ),
      ModelCovers (sampleLaw P n) (K n) (prior n) (A n) (W n) (ν n) (B n)
        S d e u w m E T L ξ (n*v n) (r n)) :
    Tendsto (fun n => ∫⁻ x, R n x (A n) ∂sampleLaw P n) atTop (𝓝 0) ∧
      Rejects atTop (sampleLaw P) R A := by
  suffices h : Tendsto (fun n => ∫⁻ x, R n x (A n) ∂sampleLaw P n) atTop (𝓝 0) from
    ⟨h,rejects_of_mean hA h⟩
  have he := tendsto_adaptiveRisk (w := fun n => prior n (W n))
    (u := fun n => ∑' i, ν n i (B n i)) ht hr hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw,hm,ht.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop 0)] with n h₀ h₁ h₂ h₃
  obtain ⟨hv,hW,hp,hkl⟩ := h₀
  obtain ⟨S,d,e,u,w,m,E,T,L,ξ,hn⟩ := h₁
  exact (hR n).lintegral_sampleLaw_le_adaptiveRisk (hK n) (hA n) hW hp hv h₂ h₃ hkl hn

end NonparametricBayes
