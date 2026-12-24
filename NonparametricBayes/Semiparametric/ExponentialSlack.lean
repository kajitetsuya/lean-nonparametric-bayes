/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.MeanVariation

/-! # Two-sided exponential distortion under a single integrable envelope
GV (2017), Theorem 12.8, pp. 371–372. An additive comparison works uniformly over events, including events outside the sieve.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {a b w κ : ℝ}

theorem distortion_upper (ha : 0 ≤ a) (hb : 0 < b) (h : 2*a ≤ b) (hw : 0 ≤ w) :
    exp (a*w) ≤ 1+(2*a/b)*exp (b*w) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-(a*w))) (exp_pos (a*w)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he
  have hh : a*w ≤ (2*a/b)*exp (b*w-a*w) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    have hl := mul_le_mul_of_nonneg_right h hw
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (b*w-a*w)) ha,
      mul_le_mul_of_nonneg_left hl ha]
  have hk := mul_le_mul_of_nonneg_right hh (exp_pos (a*w)).le
  rw [mul_assoc (2*a/b),← exp_add,sub_add_cancel] at hk
  linarith

theorem distortion_lower (ha : 0 ≤ a) (hb : 0 < b) (hw : 0 ≤ w) (hk : 0 ≤ κ) :
    1 ≤ (1-κ)*exp (-(a*w)) + κ + (2*a/b)*exp (b*w) := by
  have hl : a*w ≤ (2*a/b)*exp (b*w) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (b*w)) ha,
      mul_nonneg ha (mul_nonneg hb.le hw)]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hw))
  nlinarith [add_one_le_exp (-(a*w)),mul_le_mul_of_nonneg_left hu hk]

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {W : X → ℝ}

omit [IsProbabilityMeasure P] in
theorem integrable_exp_small (hm : Measurable W) (hn : ∀ x, 0 ≤ W x)
    (hi : Integrable (fun x => exp (b*W x)) P) (h : a ≤ b) :
    Integrable (fun x => exp (a*W x)) P := by
  refine hi.mono' (measurable_const.mul hm).exp.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact mul_le_mul_of_nonneg_right h (hn _)

theorem event_slack (hn : ∀ x, 0 ≤ W x) (hi : Integrable (fun x => exp (b*W x)) P)
    (A : Set X) (ha : 0 ≤ a) (hb : 0 < b) (h : 2*a ≤ b) :
    (∫ x in A, exp (a*W x) ∂P) ≤ P.real A+(2*a/b)*(∫ x, exp (b*W x) ∂P) := by
  have ht := hi.const_mul (2*a/b)
  have hu := integral_mono_of_nonneg (μ := P.restrict A)
    (f := fun x => exp (a*W x)) (ae_of_all _ fun _ => (exp_pos _).le)
    ((integrable_const 1).add ht.integrableOn)
    (ae_of_all _ fun x => distortion_upper ha hb h (hn x))
  refine hu.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const 1) ht.integrableOn,setIntegral_const,smul_eq_mul,mul_one,
    integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)) (by positivity))

end NonparametricBayes.LocalAsymptoticNormality
