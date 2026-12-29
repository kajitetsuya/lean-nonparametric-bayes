/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerMoments

/-! # A data-uniform reserve for powered Gaussian likelihoods
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 2, PDF p. 7. Both signs of the coefficient are
allowed. The multiplier can be one. The small interval events are
under the exact normalized power law, including the Laplace case.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_scalar
    isMarkovKernel_observe
variable {ρ p t s : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem measure_law_Icc_pos (hp : 0 < p) {x : ℝ} (hx : -1 ≤ x) (hy : x ≤ 0) :
    0 < law p (Icc x (x+1)) := by
  rw [law,withDensity_apply _ measurableSet_Icc]
  refine lt_of_lt_of_le (b := ∫⁻ _z in Icc x (x+1), (Z p)⁻¹*e (-(1/p))) ?_
    (setLIntegral_mono' measurableSet_Icc fun z hz => ?_)
  · rw [setLIntegral_const,Real.volume_Icc,add_sub_cancel_left,ENNReal.ofReal_one,mul_one]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (Z_mem_Ioo_zero hp).2.ne).ne' (e_pos _).ne'
  have he : |z| ≤ 1 := abs_le.mpr ⟨hx.trans hz.1,hz.2.trans (by linarith)⟩
  exact mul_le_mul' le_rfl (e_mono (neg_le_neg (div_le_div_of_nonneg_right
    (rpow_le_one (abs_nonneg _) he hp.le) hp.le)))

theorem reserve_pos (hp : 0 < p) : 0 < HeavyTailedSeries.reserve (law p) 1 := by
  refine HeavyTailedSeries.reserve_pos ?_ ?_ _
  · simpa using measure_law_Icc_pos hp (by norm_num : (-1:ℝ) ≤ 0) le_rfl
  simpa using measure_law_Icc_pos hp le_rfl (by norm_num)

omit [IsProbabilityMeasure H] in
theorem reserve_le_lintegral_scaleLaw (hr : 0 < ρ) (hu : ρ ≤ 1) (ht : |t*s| ≤ 1) (y : ℝ) :
    HeavyTailedSeries.reserve H 1 ≤ ∫⁻ f, weight ρ t y f ∂scaleLaw H s := by
  let S := {f | 0 ≤ y*(t*f) ∧ |t*f| ≤ 1}
  have hm : MeasurableSet S :=
    (measurableSet_le (measurable_const (a := (0:ℝ)))
      (show Measurable (fun f => y*(t*f)) by fun_prop)).inter
        (measurableSet_le (show Measurable (fun f => |t*f|) by fun_prop) (measurable_const (a := (1:ℝ))))
  have hs' : min (H (Icc 0 1)) (H (Icc (-1) 0)) ≤ scaleLaw H s S := by
    rw [scaleLaw,Measure.map_apply (by fun_prop) hm]
    have aux (z : ℝ) (hz : |z| ≤ 1) (he : 0 ≤ y*(t*s)*z) :
        z ∈ (fun z => s*z) ⁻¹' S := by
      change 0 ≤ y*(t*(s*z)) ∧ |t*(s*z)| ≤ 1
      rw [← mul_assoc t,← mul_assoc y,abs_mul]
      exact ⟨he,(mul_le_of_le_one_right (abs_nonneg _) hz).trans ht⟩
    rcases le_total 0 (y*(t*s)) with h|h
    · exact (min_le_left _ _).trans (measure_mono fun z hz =>
        aux z (by rw [abs_of_nonneg hz.1];exact hz.2) (mul_nonneg h hz.1))
    exact (min_le_right _ _).trans (measure_mono fun z hz =>
      aux z (by rw [abs_of_nonpos hz.2];linarith [hz.1]) (mul_nonneg_of_nonpos_of_nonpos h hz.2))
  refine (mul_le_mul' le_rfl hs').trans ?_
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hm ?_) (setLIntegral_le_lintegral S _)
  intro f hf
  have hh : -(1^2/2:ℝ) ≤ score t y f := by
    unfold score
    nlinarith [hf.1,pow_le_pow_left₀ (abs_nonneg _) hf.2 2,sq_abs (t*f)]
  exact e_mono (le_trans (by nlinarith : -(1^2/2:ℝ) ≤ ρ*(-(1^2/2:ℝ)))
    (mul_le_mul_of_nonneg_left hh hr.le))

theorem measure_scalar_le (hr : 0 < ρ) (hu : ρ ≤ 1) (ht : |t*s| ≤ 1)
    {A : Set ℝ} (ha : MeasurableSet A) (y : ℝ) :
    scalar (scaleLaw H s) ρ t y A ≤ (HeavyTailedSeries.reserve H 1)⁻¹ *
      (e (y^2/2)*scaleLaw H s A) := by
  rw [scalar,updateKernel_apply,weightedUpdate_apply (scalar_normalizer_mem_Ioo _ _ _ _ hr.le) ha,
    ENNReal.div_eq_inv_mul]
  refine mul_le_mul' (ENNReal.inv_le_inv.mpr (reserve_le_lintegral_scaleLaw hr hu ht y)) ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' ha fun f _ => e_mono ?_
  rw [score_eq]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr.le).trans
    (mul_le_of_le_one_left (by positivity) hu)

end NonparametricBayes.TemperedPosterior
