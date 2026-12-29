/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalFourth
public import NonparametricBayes.GaussianProcess.NegativeFlags

/-! # A marginal fourth moment certificate for dispersed posteriors
Rosa, arXiv:2512.20503v1, Theorem 1. Only two scalar moments are used. These can be
computed conditionally or averaged over the response as well as
the posterior. There is no independence assumption across labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v : ℝ}

theorem le_fourth (hv : 0 < v) (hm : Measurable X)
    (hi : Integrable (fun x => X x ^ 2) P)
    (hj : Integrable (fun x => X x ^ 4) P)
    (he : v ≤ ∫ x, X x ^ 2 ∂P)
    (hf : (∫ x, X x ^ 4 ∂P) ≤ 3*v^2) :
    3/16 ≤ P.real {x | v/4 ≤ X x ^ 2} := by
  let A := {x | v/4 ≤ X x ^ 2}
  have ha : MeasurableSet A := measurableSet_le measurable_const (hm.pow_const 2)
  have h (x) : 8*v*(X x ^ 2) ≤ X x ^ 4 + 2*v^2 + 16*v^2*flag A x := by
    by_cases hx : x ∈ A
    · rw [flag,indicator_of_mem hx]
      nlinarith [sq_nonneg (X x ^ 2-4*v)]
    rw [flag,indicator_of_notMem hx]
    have hh : X x ^ 2 < v/4 := lt_of_not_ge hx
    nlinarith [mul_le_mul_of_nonneg_left hh.le hv.le,sq_nonneg (X x ^ 2)]
  have h₁ := hj.add (integrable_const (2*v^2))
  have h₂ := (flag_integrable P ha).const_mul (16*v^2)
  have hh := integral_mono (hi.const_mul (8*v)) (h₁.add h₂) h
  change (∫ x, 8*v*(X x^2) ∂P) ≤ ∫ x, (fun x => X x^4+2*v^2) x + 16*v^2*flag A x ∂P at hh
  have h₃ : Integrable (fun x => X x^4+2*v^2) P := h₁
  rw [integral_const_mul,integral_add h₃ h₂] at hh
  rw [integral_add hj (integrable_const _),integral_const_mul,integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_flag_eq_measureReal P ha] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  change v^2 * (3/16) ≤ v^2 * P.real A
  linarith [mul_le_mul_of_nonneg_left he hv.le]

theorem le_gaussian_quarter {w : ℝ≥0} (hw : 0 < w) :
    3/16 ≤ (gaussianReal 0 w).real {x | (w:ℝ)/4 ≤ x^2} :=
  le_fourth (X := id) (by exact_mod_cast hw) measurable_id
    (normal_pow_integrable _ _ 2) (normal_pow_integrable _ _ 4)
    (normal_second_eq w).ge (normal_fourth_eq w).le

end NonparametricBayes.RidgeRegression
