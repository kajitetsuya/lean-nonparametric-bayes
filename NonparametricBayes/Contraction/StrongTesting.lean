/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Strong
public import NonparametricBayes.Contraction.Disintegration

/-!
# Strong rejection from eventual evidence

GV (2017), Theorem 6.17, p. 139. Testing and evidence each have their own
almost sure event. The integrated miss criterion is a weighted series, and
the prior, experiment, and bad set can change across rows.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

/-- The assertion concerns a full posterior version and a simultaneous lower
density of its predictive law, without any joint-model domination premise. -/
theorem IsPosterior.weighted_miss_le {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R] (hr : IsPosterior π K R)
    {P : Measure X} {A : Set Θ} (ha : MeasurableSet A)
    {Z b : X → ℝ≥0∞} (hz : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    (hb : Measurable b) :
    (∫⁻ x, Z x * (R x A * b x) ∂P) ≤ ∫⁻ θ in A, ∫⁻ x, b x ∂K θ ∂π := by
  rw [← hr.integrate_eq ha hb]
  exact (lintegral_withDensity_eq_lintegral_mul P hz ((R.measurable_coe ha).mul hb)).symm.le.trans
    (lintegral_mono' hl le_rfl)

/-- For any sequence of experiments, pathwise lower evidence and vanishing
type I error suffice alongside a summable prior-integrated miss bound.
The sample rows need not be independent. Compare GV 6.17(a). -/
theorem ae_tendsto_rejection_of_evidence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ X : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} {π : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (π n)]
    {K : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    {Y : ∀ n, Ω → X n} (hy : ∀ n, MeasurePreserving (Y n) μ (P n))
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (A : ∀ n, Set (Θ n)) (ha : ∀ n, MeasurableSet (A n))
    (Z : ∀ n, X n → ℝ≥0∞) (hz : ∀ n, Measurable (Z n))
    (hl : ∀ n, (P n).withDensity (Z n) ≤ K n ∘ₘ π n)
    (z : ℕ → ℝ≥0∞) (hz₀ : ∀ n, z n ∈ Ioo 0 ∞)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, z n ≤ Z n (Y n ω))
    (a b : ∀ n, X n → ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hab : ∀ n x, 1 ≤ a n x + b n x)
    (hsize : ∀ᵐ ω ∂μ, Tendsto (fun n => a n (Y n ω)) atTop (𝓝 0))
    (hmiss : (∑' n, (z n)⁻¹ * ∫⁻ θ in A n, ∫⁻ x, b n x ∂K n θ ∂π n) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => R n (Y n ω) (A n)) atTop (𝓝 0) := by
  let f := fun n x => (z n)⁻¹ * (Z n x * (R n x (A n) * b n x))
  have hf (n) : Measurable (f n) :=
    measurable_const.mul ((hz n).mul (((R n).measurable_coe (ha n)).mul (hb n)))
  have hv : (∑' n, ∫⁻ ω, f n (Y n ω) ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top hmiss (tsum_le_tsum fun n => ?_)
    rw [(hy n).lintegral_comp (hf n)]
    unfold f
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hz₀ n).1.ne')]
    exact mul_le_mul' le_rfl ((hR n).weighted_miss_le (ha n) (hz n) (hl n) (hb n))
  have ht := ae_tendsto_rejects_of_summable (f := fun n ω => f n (Y n ω))
    (fun n => ((hf n).comp (hy n).measurable).aemeasurable) hv
  filter_upwards [he, hsize, ht] with ω he' ha' ht'
  have hu := ha'.add ht'
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [he'] with n hn
  have hq : R n (Y n ω) (A n) ≤ 1 := prob_le_one
  apply (split_risk_le hq (hab n (Y n ω)) le_rfl).trans
  apply add_le_add le_rfl
  calc
    _ = (z n)⁻¹ * (z n * (R n (Y n ω) (A n) * b n (Y n ω))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (hz₀ n).1.ne' (hz₀ n).2.ne, one_mul, mul_comm]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hn le_rfl)

end NonparametricBayes
