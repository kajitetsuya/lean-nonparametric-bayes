/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWeightEvidence

/-! # Constants in a direct fractional-posterior tail proof
Bhattacharya, Pati, and Yang (2019), Theorem 3.1, p. 47.
Write m = n ε², x = (D-1+t)m, y = t m. The tangent is
taken at three quarters of x.
-/
@[expose] public section
namespace NonparametricBayes

theorem fractional_odds_decay_le (x y : ℝ) :
    Real.exp (3*x/4) * ((Real.exp y-1)*Real.exp (-(x+2*y))) ≤ Real.exp (-(x/4))/4 := by
  have h : Real.exp y - 1 ≤ Real.exp (2*y)/4 := by
    rw [two_mul,Real.exp_add,← sq]
    nlinarith [sq_nonneg (Real.exp y - 2)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, ← mul_div_assoc,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem quadratic_decay_le {x : ℝ} (hx : 0 < x) : x^2 * Real.exp (-(x/4)) ≤ 16 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h : x/4 ≤ Real.exp (x/8) := by
    rw [show x/8 = 2*(x/16) by ring,two_mul,Real.exp_add,← sq]
    nlinarith [sq_nonneg (x/16-1),Real.add_one_le_exp (x/16)]
  rw [show x/4 = 2*(x/8) by ring,two_mul,Real.exp_add,← sq]
  nlinarith [Real.exp_pos (x/8)]

theorem fractional_tail_constants_le {m x : ℝ} (hm : 2 ≤ m) (hx : 0 < x) (y : ℝ) :
    m/(3*x/4)^2 + 2/(3*x/4) * Real.exp (0+3*x/4) *
      ((Real.exp y-1)*Real.exp (-(x+2*y))) ≤ (1+2/(3*x/4))*(2*m/x^2) := by
  rw [zero_add,mul_assoc (2/(3*x/4))]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fractional_odds_decay_le x y) (by positivity : 0 ≤ 2/(3*x/4))))
  have h : x^2 * Real.exp (-(x/4)) ≤ 8*m := (quadratic_decay_le hx).trans (by linarith)
  field_simp
  nlinarith [mul_pos hx (show 0 < m by linarith)]

end NonparametricBayes
