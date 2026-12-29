/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixingMass
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # An ordinary-smooth target with a broad right tail
GV (2017), (9.9)–(9.10), p. 241, and Proposition 9.14(ii),
pp. 246–248. At β=1 the integer strictly below β is zero.
The two-sided exponential density is positive and log-Lipschitz.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace NonparametricBayes

def laplaceProfile (x : ℝ) := exp (-|x|)/2
/-- The standard Laplace law, with density `exp (-|x|) / 2`. -/
def laplaceTruth := profileLaw volume laplaceProfile

theorem laplaceProfile_pos (x : ℝ) : 0 < laplaceProfile x := by
  unfold laplaceProfile
  positivity

theorem isUnitDensity_laplaceProfile : IsUnitDensity volume laplaceProfile := by
  have hi := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic 0)
  have hj := (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  have he : laplaceProfile = fun x => ((Iic (0:ℝ)).indicator exp x+
      (Ioi (0:ℝ)).indicator (fun y => exp (-y)) x)/2 := by
    funext x
    rcases le_or_gt x 0 with h|h
    · simp [laplaceProfile,h,not_lt.mpr h,abs_of_nonpos h]
    simp [laplaceProfile,h,not_le.mpr h,abs_of_pos h]
  refine ⟨by unfold laplaceProfile;fun_prop,ae_of_all _ fun x => (laplaceProfile_pos x).le,?_⟩
  rw [he]
  refine ⟨(hi.add hj).div_const _,?_⟩
  rw [integral_div,integral_add hi hj,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,integral_exp_Iic_zero,integral_exp_neg_Ioi_zero]
  norm_num

theorem isProbabilityMeasure_laplaceTruth : IsProbabilityMeasure laplaceTruth :=
  isUnitDensity_laplaceProfile.isProbabilityMeasure_profileLaw

theorem laplaceProfile_le_exp (x : ℝ) : laplaceProfile x ≤ exp (-1*‖x‖^1) := by
  rw [Real.norm_eq_abs,pow_one,neg_one_mul,laplaceProfile]
  exact div_le_self (exp_pos _).le one_le_two

theorem laplaceProfile_ratio_le (x y : ℝ) :
    laplaceProfile y ≤ laplaceProfile x*exp |y-x| := by
  rw [laplaceProfile,laplaceProfile,div_mul_eq_mul_div,← exp_add]
  apply div_le_div_of_nonneg_right _ zero_le_two
  rw [exp_le_exp]
  linarith [abs_sub_le x y 0,abs_sub_comm x y,show |x| ≤ |x-y|+|y| from by
    simpa using abs_sub_le x y 0]

theorem abs_laplaceProfile_le_exp (x y : ℝ) :
    |laplaceProfile (x+y)-laplaceProfile x| ≤ exp 1*laplaceProfile x*exp (‖y‖^2)*‖y‖ := by
  have hh := laplaceProfile_ratio_le x (x+y)
  have hh' := laplaceProfile_ratio_le (x+y) x
  rw [abs_sub_comm] at hh'
  rw [add_sub_cancel_left] at hh hh'
  have ha : exp |y|-1 ≤ exp |y| * |y| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-|y|)) (exp_pos |y|).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    linarith
  have he : exp |y| ≤ exp 1*exp (|y|^2) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [sq_abs y,sq_nonneg (|y|-1)]
  have h₀ := (laplaceProfile_pos x).le
  have h₁ := mul_le_mul_of_nonneg_left ha h₀
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg h₀ (abs_nonneg y))
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right hh' (exp_pos (-|y|)).le
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h₃
    have h₄ := mul_le_mul_of_nonneg_left (add_one_le_exp (-|y|)) h₀
    have h₅ := mul_le_mul_of_nonneg_left (one_le_exp (abs_nonneg y)) (mul_nonneg h₀ (abs_nonneg y))
    linarith
  linarith

theorem integrable_sq_exp_one :
    Integrable (fun x => (exp 1*laplaceProfile x/laplaceProfile x)^2) laplaceTruth := by
  have hi := isProbabilityMeasure_laplaceTruth
  simp_rw [fun x => mul_div_cancel_right₀ (exp 1) (laplaceProfile_pos x).ne']
  exact integrable_const _

theorem measureReal_laplaceTruth_eq_exp {r : ℝ} (hr : 0 ≤ r) :
    laplaceTruth.real (Ioi r) = exp (-r)/2 := by
  rw [laplaceTruth,
      isUnitDensity_laplaceProfile.measureReal_profileLaw_eq_integral_restrict measurableSet_Ioi,←
        integral_exp_neg_Ioi r,← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    rw [laplaceProfile,abs_of_pos (hr.trans_lt hx)]

theorem broadTarget_laplaceTruth : BroadTarget laplaceTruth := by
  have hi := isProbabilityMeasure_laplaceTruth
  constructor
  · have he := measureReal_union_le (μ := laplaceTruth) (Icc (-2:ℝ) 2) (Ioi 2)
    have hs : Ioi (0:ℝ) ⊆ Icc (-2:ℝ) 2 ∪ Ioi 2 := by
      intro x hx
      rcases le_or_gt x 2 with h|h
      · exact Or.inl ⟨by linarith [show 0 < x from hx],h⟩
      exact Or.inr h
    have ht := (measureReal_mono hs).trans he
    rw [measureReal_laplaceTruth_eq_exp le_rfl,measureReal_laplaceTruth_eq_exp zero_le_two,neg_zero,
        exp_zero,exp_neg] at ht
    have hh : (exp 2)⁻¹ ≤ 1/2 := by rw [one_div];exact inv_anti₀ zero_lt_two (by linarith [add_one_le_exp 2])
    linarith
  filter_upwards [eventually_ge_atTop (8192:ℝ)] with r hr
  have he : 8 ≤ exp (-(3*r)-(-(r^2)/2048)) := by
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ r)]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
  refine le_trans ?_ (measureReal_mono (μ := laplaceTruth)
    (show Ioi (3*r) ⊆ Ici (3*r) from Ioi_subset_Ici_self))
  rw [measureReal_laplaceTruth_eq_exp (by linarith),mixtureThreshold]
  linarith

end NonparametricBayes
