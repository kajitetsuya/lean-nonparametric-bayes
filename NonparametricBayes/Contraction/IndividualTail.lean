/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LowerRate
public import NonparametricBayes.Contraction.Likelihood

/-! # Posterior control using only individual likelihood ratios
GV (2017), Theorems 8.20 and 8.35, pp. 207 and 219. There is no
choice of a jointly measurable density. The averaged object is the
expectation of a bounded observable under the sampling kernel.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X}

theorem individual_tail_transfer_le {f : X → ℝ≥0∞}
    (hf : Measurable f) (hb : ∀ x, f x ≤ 1) {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞) :
    (∫⁻ x, f x ∂P) ≤ P {x | Q.rnDeriv P x < z} + z⁻¹ * ∫⁻ x, f x ∂Q := by
  let E := {x | Q.rnDeriv P x < z}
  have he : MeasurableSet E := measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const
  have hm : Measurable (fun x => Q.rnDeriv P x * f x) := (Measure.measurable_rnDeriv Q P).mul hf
  have hg : Measurable (E.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator he
  calc
    _ ≤ ∫⁻ x, E.indicator 1 x + z⁻¹ * (Q.rnDeriv P x * f x) ∂P := by
      refine lintegral_mono fun x => ?_
      by_cases h : x ∈ E
      · rw [indicator_of_mem h,Pi.one_apply]
        exact (hb x).trans le_self_add
      rw [indicator_of_notMem h,zero_add]
      have hh : z ≤ Q.rnDeriv P x := le_of_not_gt h
      exact (show f x = z⁻¹*(z*f x) by rw [← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul]).le.trans
        (mul_le_mul' le_rfl (mul_le_mul' hh le_rfl))
    _ ≤ _ := by
      rw [lintegral_add_left hg,lintegral_indicator_one he,
        lintegral_const_mul _ hm]
      apply add_le_add le_rfl
      apply mul_le_mul' le_rfl
      exact (lintegral_withDensity_eq_lintegral_mul P (Measure.measurable_rnDeriv _ _) hf).symm.le.trans
        (lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl)

variable {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_individual_le (hR : IsPosterior π K R)
    {A W : Set Θ} (ha : MeasurableSet A) (hw : MeasurableSet W) (hp : π W ≠ 0)
    {z e u : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    (hl : ∀ θ ∈ W, P {x | (K θ).rnDeriv P x < z} ≤ e)
    (hm : π A ≤ z * (u * π W)) :
    (∫⁻ x, R x A ∂P) ≤ e + u := by
  have h1 : (∫⁻ θ, ∫⁻ x, R x A ∂K θ ∂π) = π A := by
    rw [← Measure.lintegral_bind K.aemeasurable (R.measurable_coe ha).aemeasurable]
    simpa using hR.integrate_eq ha (measurable_const (a := (1:ℝ≥0∞)))
  apply (ENNReal.mul_le_mul_iff_left hp (measure_ne_top _ _)).mp
  rw [add_mul,← setLIntegral_const]
  refine le_trans (b := ∫⁻ θ in W, e + z⁻¹ * (∫⁻ x, R x A ∂K θ) ∂π) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hw] with θ hθ
    exact (individual_tail_transfer_le (P := P) (Q := K θ) (R.measurable_coe ha)
      (fun _ => prob_le_one) hz ht).trans (add_le_add (hl θ hθ) le_rfl)
  rw [lintegral_add_left measurable_const,setLIntegral_const,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hz)]
  refine add_le_add le_rfl ((mul_le_mul' le_rfl
    ((setLIntegral_le_lintegral _ _).trans (h1.le.trans hm))).trans_eq ?_)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul]

end NonparametricBayes
