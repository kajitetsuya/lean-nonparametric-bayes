/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A fourth-root remainder for bounded likelihood ratios
GV (2017), Problem 8.6 and (8.58), p. 230. The estimate gives
exponential decay at the printed evidence threshold.
-/
@[expose] public section
open Real
namespace NonparametricBayes

theorem quarter_coefficient_le {y M : ℝ} (hy : 0 ≤ y) (hm : 1 ≤ M) (hu : y^4 ≤ M) :
    2*(4*y^3+3*y^2+2*y+1) ≤ 5*M*(y+1)^2 := by
  rcases le_total y 1 with h|h
  · have hp : 0 ≤ (1-y)*(8*y^2+9*y+3) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (y+1))]
  have h2 : y ≤ y^2 := by nlinarith
  have h3 : y^2 ≤ y^3 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h)]
  have h4 : y^3 ≤ y^4 := by nlinarith [mul_nonneg (pow_nonneg hy 3) (sub_nonneg.mpr h)]
  have hs : 4 ≤ (y+1)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ M by linarith)]

theorem quarter_remainder_le {x M : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ M) (hu : x ≤ M) :
    x * exp ((1/4) * log x) + 1/4 ≤ (5/4)*x + (5/8)*M*(√x-1)^2 := by
  rcases hx.eq_or_lt with e|hp
  · subst x
    norm_num
    linarith
  let y := exp ((1/4) * log x)
  have hy : 0 < y := exp_pos _
  have h4 : y^4 = x := by
    unfold y
    rw [← Real.exp_natCast_mul,show (↑(4:ℕ):ℝ)*((1/4)*log x) = log x by push_cast;ring,
      Real.exp_log hp]
  have h2 : √x = y^2 := by
    rw [← h4,show y^4 = (y^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have h := quarter_coefficient_le hy.le hm (h4.le.trans hu)
  change x*y+1/4 ≤ _
  rw [h2,← h4]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (y-1))]

end NonparametricBayes
