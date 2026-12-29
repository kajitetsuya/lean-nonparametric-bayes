/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SplitNormal
public import NonparametricBayes.DirichletLimit.RadiusMoment
public import NonparametricBayes.DirichletLimit.BetaLaplace

/-! # The common exponential budget for a beta-normal split
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. One cost controls the Gaussian increment and the mass share.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open LaplaceTransform

def energy (a : ℝ≥0) (z : ℝ × ℝ) :=
  1+(2*a:ℝ)*splitSign z.1^2+(radius z.2-radius (half+a : ℝ≥0))^2

theorem energy_nonneg (a : ℝ≥0) (z : ℝ × ℝ) : 0 ≤ energy a z := by
  unfold energy;positivity

theorem energy_measurable (a : ℝ≥0) : Measurable (energy a) := by
  unfold energy splitSign radius;fun_prop

theorem lintegral_betaMeasure_le {a : ℝ≥0} (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (exp ((2*a:ℝ)*splitSign x^2/4)) ∂betaMeasure a a) ≤
      ENNReal.ofReal (exp 1) := by
  have ha' : 0 < (a:ℝ) := ha
  have hh : 0 < (half:ℝ) := half_pos
  have ht := integral_betaMeasure_le_exp_cumulant hh ha' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : (half:ℝ)*cumulant (1/2) ≤ 1 := by
    rw [cumulant,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv,neg_neg]
    change (1:ℝ)/2*log 2 ≤ 1
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := ENNReal.ofReal_le_ofReal (ht.trans (exp_le_exp.mpr he))
  rw [ofReal_integral_eq_lintegral_ofReal (beta_integrable hh ha' (1/2*a))
    (ae_of_all _ fun _ => (exp_pos _).le),
    ← map_sq_splitSign_eq_betaMeasure_half ha,lintegral_map (by fun_prop)
      (by unfold splitSign;fun_prop)] at hx
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hx
  congr 2
  ring

theorem lintegral_splitLaw_le_ofReal_exp {a : ℝ≥0} (ha : 0 < a) :
    (∫⁻ z, ENNReal.ofReal (exp (energy a z/4)) ∂splitLaw a) ≤
      ENNReal.ofReal (exp 4) := by
  let f := fun x => ENNReal.ofReal (exp ((2*a:ℝ)*splitSign x^2/4))
  let g := fun x => ENNReal.ofReal (exp ((radius x-radius (half+a : ℝ≥0))^2/4))
  have ha' : 0 < (a:ℝ) := ha
  have := isProbabilityMeasureBeta ha' ha'
  have hf : Measurable f := by unfold f splitSign;fun_prop
  have hg : Measurable g := by unfold g radius;fun_prop
  have hh : (∫⁻ x, g x ∂gammaCell (half+a)) ≤ 3 :=
    square_moment_le (X := fun x => radius x-radius (half+a : ℝ≥0))
      (by unfold radius;fun_prop) (fun _ ht => measureReal_gammaCell_le (by positivity) ht)
  have he (z : ℝ × ℝ) : ENNReal.ofReal (exp (energy a z/4)) =
      ENNReal.ofReal (exp (1/4))*(f z.1*g z.2) := by
    unfold energy f g
    rw [add_div,add_div,exp_add,exp_add,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),mul_assoc]
  unfold splitLaw
  simp_rw [he]
  have hfg : Measurable (fun z : ℝ × ℝ => f z.1*g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [lintegral_const_mul _ hfg,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  refine (mul_le_mul_right (mul_le_mul (lintegral_betaMeasure_le ha) hh bot_le bot_le) _).trans ?_
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  norm_num

end NonparametricBayes.KieferCoupling
