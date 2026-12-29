/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import NonparametricBayes.Dirichlet.GammaRestore

/-! # Removing a gamma radius from a Laplace transform
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Local quantitative alternative to the conditional CLT.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

/-- Logarithm of the unit exponential transform for arguments below one. -/
def cumulant (x : ℝ) := -log (1-x)

theorem abs_cumulant_le {x : ℝ} (h : |x| ≤ 1/2) :
    |cumulant x - x - x^2/2| ≤ 2*|x|^3 := by
  have he := abs_log_sub_add_sum_range_le (x := x) (by linarith) 2
  norm_num [Finset.sum_range_succ] at he
  unfold cumulant
  rw [show -log (1-x)-x-x^2/2 = -(x+x^2/2+log (1-x)) by ring, abs_neg]
  apply he.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg x) 3)]

theorem identity_le {x : ℝ} (hx : x < 1) : x ≤ cumulant x := by
  unfold cumulant
  linarith [log_le_sub_one_of_pos (sub_pos.mpr hx)]

theorem cumulant_sub_le {x : ℝ} (h : |x| ≤ 1/2) :
    cumulant x - x ≤ 2*x^2 := by
  have he := abs_log_sub_add_sum_range_le (x := x) (by linarith) 1
  norm_num [Finset.sum_range_succ] at he
  apply (show cumulant x - x ≤ |x+log (1-x)| by
    unfold cumulant
    linarith [(abs_le.mp (le_refl |x+log (1-x)|)).1]).trans
  apply he.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem radial_error_le {x a : ℝ} (ha : 0 < a) (hx : |x| ≤ 1/4) :
    exp (a*cumulant x) - exp (a*x) ≤
      4/a * (exp (a*cumulant (3*x)) + exp (a*cumulant (-x))) := by
  have h := cumulant_sub_le (x := x) (by linarith)
  have hk : cumulant x ≤ x+|x| := by
    nlinarith [sq_abs x,abs_nonneg x]
  have hp : exp (a*|x|) * exp (a*cumulant x) ≤
      exp (a*cumulant (3*x)) + exp (a*cumulant (-x)) := by
    rw [← exp_add, ← mul_add]
    rcases le_total 0 x with h₀|h₀
    · rw [abs_of_nonneg h₀] at hk hx ⊢
      exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((show x+cumulant x ≤ 3*x by linarith).trans (identity_le (by linarith))) ha.le))
        (exp_pos _).le
    · rw [abs_of_nonpos h₀] at hk hx ⊢
      exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((show -x+cumulant x ≤ -x by linarith).trans (identity_le (by linarith))) ha.le))
  have hq : a*(cumulant x-x) ≤ 4/a * exp (a*|x|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have he := quadratic_le_exp_of_nonneg (mul_nonneg ha.le (abs_nonneg x))
    rw [mul_pow,sq_abs] at he
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a),mul_nonneg ha.le (abs_nonneg x)]
  have hr := mul_le_mul_of_nonneg_right (add_one_le_exp (a*x-a*cumulant x))
    (exp_pos (a*cumulant x)).le
  rw [← exp_add, sub_add_cancel] at hr
  calc
    _ ≤ a*(cumulant x-x)*exp (a*cumulant x) := by linarith
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hq (exp_pos _).le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

end NonparametricBayes.LaplaceTransform
