/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SharpSeries
public import NonparametricBayes.Mixture.CauchyRegularity

/-! # Cauchy prices by direct comparison of scales
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Conditions (H1)–(H3) and (7)–(9), PDF pp. 4–5. Compare
the density outside radius r with the Cauchy density of scale r.
No moment of the standard Cauchy distribution is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

abbrev cauchy := cauchyMeasure 0 1

theorem weakTail_cauchy : WeakTail cauchy 2 := by
  refine ⟨by norm_num,fun x hx => ?_⟩
  let r : ℝ≥0 := ⟨x,hx.le⟩
  have hr : r ≠ 0 := NNReal.coe_ne_zero.mp hx.ne'
  rw [cauchy,cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurableSet_exceed x)]
  refine le_trans (b := ∫⁻ y in exceed x, ENNReal.ofReal (2/x)*cauchyPDF 0 r y)
    (setLIntegral_mono' (measurableSet_exceed x) fun y hy => ?_) ?_
  · have he : x < |y| := hy
    have hu : x^2 ≤ y^2 := by nlinarith [pow_le_pow_left₀ hx.le he.le 2,sq_abs y]
    rw [cauchyPDF,cauchyPDF,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [cauchyPDFReal_def,cauchyPDFReal_def,NNReal.coe_one,show (r:ℝ) = x from rfl,sub_zero]
    field_simp
    nlinarith
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_cauchyPDF_eq_one _ hr))).trans_eq (mul_one _)

theorem le_cauchy_interval {x w B : ℝ} (hw : 0 < w) (hb : |x|+w ≤ B) :
    ENNReal.ofReal (π⁻¹/(1+B)^2*w) ≤ cauchy (Icc x (x+w)) := by
  have hp : 0 < B := by linarith [abs_nonneg x]
  rw [cauchy,cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,withDensity_apply _ measurableSet_Icc,
    ENNReal.ofReal_mul (by positivity),
    ← show volume (Icc x (x+w)) = ENNReal.ofReal w by rw [Real.volume_Icc,add_sub_cancel_left],
    ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
  have he : |z| ≤ B := by
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,le_abs_self x,neg_le_abs x]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (cauchyProfile z)
  rw [cauchyProfile_eq]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) he 2,sq_abs z]))

theorem intervalFloor_abs_log_add_two {H : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x w B : ℝ, 0 < w → |x|+w ≤ B →
      ENNReal.ofReal (c/(1+B)^2*w) ≤ H (Icc x (x+w))) :
    IntervalFloor H (|log c|+2) 1 := by
  intro x w B hw hb
  have hp : 0 < B := by linarith [abs_nonneg x]
  have hl : 0 ≤ log (1+B) := log_nonneg (by linarith)
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le)) (h _ _ _ hw hb)
  rw [le_log_iff_exp_le (by positivity : 0 < c/(1+B)^2) |>.symm,log_div hc.ne'
    (by positivity),log_pow,logPrice,rpow_one]
  push_cast
  nlinarith [neg_le_abs (log c),mul_nonneg (abs_nonneg (log c)) hl]

theorem intervalFloor_cauchy : IntervalFloor cauchy (|log π⁻¹|+2) 1 :=
  intervalFloor_abs_log_add_two (by positivity) (fun _ _ _ => le_cauchy_interval)

end NonparametricBayes.HeavyTailedSeries
