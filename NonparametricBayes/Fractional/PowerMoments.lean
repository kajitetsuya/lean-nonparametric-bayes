/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerExponential

/-! # Uniform second moments for variable power laws
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 3, PDF pp. 7–8. No asymptotic gamma-function
estimate is needed. Scale the unit density once and use the
exponential inequality pointwise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
variable {p : ℝ}

theorem square_domination_le (hp : 0 < p) (x : ℝ) :
    |x|^(2:ℝ) ≤ (16:ℝ)^(1/p) * exp (|x|^p/(2*p)) := by
  have he : |x|^p ≤ 4*exp (|x|^p/4) := by linarith [add_one_le_exp (|x|^p/4)]
  have hh := pow_le_pow_left₀ (rpow_nonneg (abs_nonneg _) _) he 2
  rw [mul_pow,sq (exp _),← exp_add] at hh
  rw [← rpow_le_rpow_iff (by positivity) (by positivity) hp,
    mul_rpow (by positivity) (exp_pos _).le,← rpow_mul (by norm_num : (0:ℝ) ≤ 16),one_div_mul_cancel hp.ne',
    rpow_one,← exp_mul,← rpow_mul (abs_nonneg _),mul_comm (2:ℝ),rpow_mul (abs_nonneg _)]
  rw [rpow_two,show |x|^p/(p*2)*p = |x|^p/4+|x|^p/4 by field_simp;ring]
  norm_num at hh ⊢
  exact hh

theorem moment_le_ofReal_rpow (hp : 0 < p) : moment (law p) 2 ≤ ENNReal.ofReal ((64:ℝ)^(1/p)) := by
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal ((16:ℝ)^(1/p))*e (|x|^p/(2*p)) ∂law p)
    (lintegral_mono fun x => ?_) ?_
  · rw [e,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (square_domination_le hp x)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,law_exponential_eq hp,
    ← ENNReal.ofReal_mul (by positivity),← mul_rpow (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (by norm_num) (by norm_num) (by positivity))

theorem measure_law_exceed_le (hp : 0 < p) {v : ℝ} (hv : 0 ≤ v) :
    law p (exceed v) ≤ ENNReal.ofReal ((2:ℝ)^(1/p))*e (-(v^p/(2*p))) := by
  have hm : Measurable (fun x : ℝ => e (|x|^p/(2*p))) := by unfold e;fun_prop
  have hh := meas_ge_le_lintegral_div (μ := law p) hm.aemeasurable
    (e_pos (v^p/(2*p))).ne' ENNReal.ofReal_ne_top
  rw [law_exponential_eq hp,div_eq_mul_inv (ENNReal.ofReal ((2:ℝ)^(1/p))),
    show (e (v^p/(2*p)))⁻¹ = e (-(v^p/(2*p))) from by
      rw [e,e,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]] at hh
  refine le_trans (measure_mono ?_) hh
  exact fun _ h => e_mono (div_le_div_of_nonneg_right
    (rpow_le_rpow hv (le_of_lt h) hp.le) (by positivity))

theorem ofReal_le_inv_Z (hp : 0 < p) (hu : p ≤ 1) :
    ENNReal.ofReal (1/(4*(8:ℝ)^(1/p))) ≤ (Z p)⁻¹ := by
  let r := (8:ℝ)^(1/p)
  have hr : 0 < r := by unfold r;positivity
  have he : r^p = 8 := by unfold r;rw [← rpow_mul (by norm_num),one_div_mul_cancel hp.ne',rpow_one]
  have ht : law p (exceed r) ≤ ENNReal.ofReal (1/2) := by
    refine (measure_law_exceed_le hp hr.le).trans ?_
    rw [he,e,← ENNReal.ofReal_mul (by positivity),rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 1/2),one_div (2:ℝ),log_inv]
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    field_simp
    nlinarith [log_pos (by norm_num : (1:ℝ) < 2)]
  have hP := isProbabilityMeasure_law hp
  have hm : ENNReal.ofReal (1/2) ≤ law p (Icc (-r) r) := by
    have hx : (Icc (-r) r)ᶜ = exceed r := by ext x;simp [exceed,← abs_le]
    rw [← hx,prob_compl_eq_one_sub measurableSet_Icc] at ht
    have hh : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)];norm_num
    have hz := tsub_le_iff_right.mp ht
    rw [← hh] at hz
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hz
  have hc : law p (Icc (-r) r) ≤ (Z p)⁻¹*ENNReal.ofReal (2*r) := by
    rw [law,withDensity_apply _ measurableSet_Icc,← show volume (Icc (-r) r) =
      ENNReal.ofReal (2*r) by rw [Real.volume_Icc];congr 1;ring,← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_one.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        0 ≤ |x|^p/p))))).trans_eq (mul_one _)
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*r)).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans ?_ (hm.trans hc)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (show 1/(4*r)*(2*r) = 1/2 by field_simp;norm_num))

end NonparametricBayes.TemperedPosterior
