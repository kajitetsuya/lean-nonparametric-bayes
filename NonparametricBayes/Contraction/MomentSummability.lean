/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! # Summability at the evidence radius
GV (2017), Theorem 8.9, pp. 197–198. The radius in these statements
is the one controlling the witness, even if the testing scale is larger.
-/
@[expose] public section
open Real Filter
namespace NonparametricBayes

theorem exponential_le_power {x k : ℝ} (hx : 0 < x) (hk : 0 ≤ k) :
    exp (-(x^2)) ≤ exp (k^2) * x^(-k) := by
  rw [Real.rpow_def_of_pos hx,← exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hk,
    sq_nonneg (x-k),sq_nonneg k,sq_nonneg x]

theorem evidence_exp_summable {r : ℕ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hr : ∀ᶠ n : ℕ in atTop, 0 < r n)
    (h : Summable (fun n : ℕ => (√n * r n)^(-k))) :
    Summable (fun n : ℕ => exp (-(n*(r n)^2))) := by
  refine (h.mul_left (exp (k^2))).of_norm_bounded_eventually_nat ?_
  filter_upwards [hr,eventually_gt_atTop 0] with n hn hn'
  have hh := exponential_le_power (show 0 < √n * r n by positivity) hk
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hh
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact hh

/-- The polynomial criterion k(1−2α)>2. No upper bound, monotonicity, or
regular variation condition on r is required. -/
theorem polynomial_evidence_summable {r : ℕ → ℝ} {α k c : ℝ} (hc : 0 < c)
    (hk : 0 ≤ k) (ha : 2 < k*(1-2*α))
    (hr : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(-α) ≤ r n) :
    Summable (fun n : ℕ => (√n * r n)^(-k)) := by
  have hs := Real.summable_nat_rpow.mpr
    (show (1/2-α)*(-k) < -1 by linarith)
  refine (hs.mul_left (c^(-k))).of_norm_bounded_eventually_nat ?_
  filter_upwards [hr,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg n)
  have h2 : 0 < √n * (c * (n:ℝ)^(-α)) := by positivity
  have h3 := Real.rpow_le_rpow_of_nonpos h2 h1 (neg_nonpos.mpr hk)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h2.le.trans h1) _)]
  refine h3.trans_eq ?_
  rw [show √n * (c * (n:ℝ)^(-α)) = c * (n:ℝ)^(1/2-α) by
        rw [sub_eq_add_neg,Real.rpow_add hp,← Real.sqrt_eq_rpow]; ring,
      Real.mul_rpow hc.le (by positivity),Real.rpow_mul hp.le]

end NonparametricBayes
