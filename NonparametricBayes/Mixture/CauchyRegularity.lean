/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Smoothness without an exponential tail
GV (2017), (9.9)–(9.10), p. 241, and Lemma 9.11, p. 243.
At β=2 the highest required derivative has order one.
The standard Cauchy density satisfies the two numbered
conditions with L=4p and c=1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace NonparametricBayes

def cauchyProfile : ℝ → ℝ := cauchyPDFReal 0 1

def cauchySlope (x : ℝ) := -2*x/(x^2+1)

theorem cauchyProfile_eq (x : ℝ) : cauchyProfile x = π⁻¹/(x^2+1) := by
  simp [cauchyProfile,cauchyPDFReal,div_eq_mul_inv]

theorem cauchyProfile_pos (x : ℝ) : 0 < cauchyProfile x :=
  cauchyPDF_pos 0 one_ne_zero x

theorem isUnitDensity_cauchyProfile : IsUnitDensity volume cauchyProfile :=
  ⟨measurable_cauchyPDFReal _ _,ae_of_all _ fun x => (cauchyProfile_pos x).le,
    integrable_cauchyPDFReal 0,integral_cauchyPDFReal_eq_one 0 one_ne_zero⟩

theorem abs_cauchySlope_le_one (x : ℝ) : |cauchySlope x| ≤ 1 := by
  rw [cauchySlope,abs_div,abs_of_pos (by positivity : 0 < x^2+1),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]

theorem hasDerivAt_cauchyProfile (x : ℝ) :
    HasDerivAt cauchyProfile (cauchyProfile x*cauchySlope x) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).add_const 1).inv
    (by positivity : x^2+1 ≠ 0)).const_mul π⁻¹
  rw [show cauchyProfile = (fun x : ℝ => π⁻¹/(x^2+1)) from funext cauchyProfile_eq]
  simp only [div_eq_mul_inv,cauchySlope]
  convert h using 1
  push_cast
  field_simp

theorem abs_cauchySlope_le (x z : ℝ) : |cauchySlope z-cauchySlope x| ≤ 2*|z-x| := by
  have he : cauchySlope z-cauchySlope x =
      2*(z-x)*((x*z-1)/((x^2+1)*(z^2+1))) := by
    unfold cauchySlope
    field_simp
    ring
  have hh : |x*z-1| ≤ (x^2+1)*(z^2+1) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-z),sq_nonneg (x+z),sq_nonneg (x*z)]
  rw [he,abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_div,abs_of_pos (by positivity :
    0 < (x^2+1)*(z^2+1))]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr hh)

theorem abs_cauchyProfile_le_cauchyProfile (x y : ℝ) :
    |cauchyProfile (x+y)-cauchyProfile x| ≤ cauchyProfile x*|y| *(1+|y|) := by
  let z := x+y
  have he : cauchyProfile z-cauchyProfile x = cauchyProfile x*y*((-2*z+y)/(z^2+1)) := by
    rw [cauchyProfile_eq,cauchyProfile_eq]
    unfold z
    field_simp
    ring
  have hh : |(-2*z+y)/(z^2+1)| ≤ 1+|y| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < z^2+1),div_le_iff₀ (by positivity)]
    refine (abs_add_le _ _).trans ?_
    have ht : |-2*z| ≤ z^2+1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)]
    nlinarith [mul_nonneg (abs_nonneg y) (sq_nonneg z)]
  rw [he,abs_mul,abs_mul,abs_of_pos (cauchyProfile_pos x)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (cauchyProfile_pos _).le (abs_nonneg _))

theorem abs_deriv_cauchyProfile_le_cauchyProfile (x y : ℝ) :
    |deriv cauchyProfile (x+y)-deriv cauchyProfile x| ≤
      4*cauchyProfile x*exp (y^2)*|y| := by
  have hp := cauchyProfile_pos x
  have he : 3+|y| ≤ 4*exp (y^2) := by
    nlinarith [Real.add_one_le_exp (y^2),sq_abs y,sq_nonneg (2*|y|-1)]
  rw [(hasDerivAt_cauchyProfile _).deriv,(hasDerivAt_cauchyProfile _).deriv,
    show cauchyProfile (x+y)*cauchySlope (x+y)-cauchyProfile x*cauchySlope x =
      (cauchyProfile (x+y)-cauchyProfile x)*cauchySlope (x+y)+
      cauchyProfile x*(cauchySlope (x+y)-cauchySlope x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp]
  have ht := abs_cauchySlope_le x (x+y)
  rw [add_sub_cancel_left] at ht
  refine (add_le_add
      (mul_le_mul (abs_cauchyProfile_le_cauchyProfile x y) (abs_cauchySlope_le_one (x+y))
    (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left ht hp.le)).trans ?_
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hp.le (abs_nonneg y))]

theorem integrable_sq_cauchyProfile_div_cauchyProfile :
    Integrable (fun x => (4*cauchyProfile x/cauchyProfile x)^2+
      (|deriv cauchyProfile x|/cauchyProfile x)^4) (profileLaw volume cauchyProfile) := by
  have hi := isUnitDensity_cauchyProfile.isProbabilityMeasure_profileLaw
  have he (x : ℝ) : (4*cauchyProfile x/cauchyProfile x)^2+
      (|deriv cauchyProfile x|/cauchyProfile x)^4 = 16+|cauchySlope x|^4 := by
    rw [(hasDerivAt_cauchyProfile _).deriv,abs_mul,abs_of_pos (cauchyProfile_pos _),
      mul_div_cancel_right₀ _ (cauchyProfile_pos x).ne',mul_div_cancel_left₀ _ (cauchyProfile_pos x).ne']
    norm_num
  simp_rw [he]
  have hm : Measurable (fun x => 16+|cauchySlope x|^4) := by unfold cauchySlope;fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 17
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_cauchySlope_le_one x) 4
  norm_num at ht
  linarith

end NonparametricBayes
