/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.PowerProfile
public import NonparametricBayes.Coverage.FilterComparison

/-! # Uniform logarithmic moments up to fourth order
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. The bounds include the critical case a=p=0 without requiring a first-order trace bound for the posterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

def logScale (N : ℝ) := 1+log N
def price (B : ℝ) := (8:ℝ)^4*B^2

theorem one_le_logScale {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logScale x :=
  le_add_of_nonneg_right (log_nonneg hx)

theorem logScale_mono {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    logScale x ≤ logScale y := add_le_add le_rfl (log_le_log hx hy)

theorem relative_log_le {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    logScale y ≤ logScale x * (8*(y/x)^(1/8:ℝ)) := by
  have hp := zero_lt_one.trans_le hx
  have hq := hp.trans_le hy
  have ht := (one_le_div hp).mpr hy
  have he := log_le_sub_one_of_pos (show 0 < (y/x)^(1/8:ℝ) by positivity)
  rw [log_rpow (by positivity),log_div hq.ne' hp.ne'] at he
  have hh := one_le_rpow ht (by norm_num : 0 ≤ (1/8:ℝ))
  unfold logScale
  nlinarith [mul_le_mul_of_nonneg_left hh (log_nonneg hx),log_nonneg hx]

theorem profile_le {N B x z : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hx : 1 ≤ x) (hz : 0 ≤ z) (hu : z ≤ 1)
    (ht : N ≤ x → z ≤ B*(N/x)) {j : ℕ} (hj : j ≤ 4) :
    (logScale x)^j * z^2 ≤ price B * (logScale N)^j *
      (if x ≤ N then (1:ℝ) else (N/x)^(3/2:ℝ)) := by
  have hp := zero_lt_one.trans_le hN
  have hq := zero_lt_one.trans_le hx
  have hl := zero_lt_one.trans_le (one_le_logScale hN)
  have hk := zero_lt_one.trans_le (one_le_logScale hx)
  have hb := zero_lt_one.trans_le hB
  split
  · rename_i h
    rw [mul_one]
    refine (mul_le_mul (pow_le_pow_left₀ hk.le (logScale_mono hq h) j)
      (show z^2 ≤ 1 by nlinarith) (sq_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 8^4) (one_le_pow₀ hB))
  rename_i h
  have hxy := le_of_not_ge h
  have hr := relative_log_le hN hxy
  have he : 1 ≤ 8*(x/N)^(1/8:ℝ) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_rpow ((one_le_div hp).mpr hxy) (by norm_num))
  have ha := pow_le_pow_left₀ hk.le hr j
  rw [mul_pow] at ha
  have hc := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he hj) (by positivity))
  refine (mul_le_mul hc (pow_le_pow_left₀ hz (ht hxy) 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  have hw : ((x/N)^(1/8:ℝ))^4*(N/x)^2 = (N/x)^(3/2:ℝ) := by
    rw [show x/N = (N/x)⁻¹ from (inv_div _ _).symm,inv_rpow (by positivity),
      ← rpow_neg (by positivity),← rpow_mul_natCast (by positivity),← rpow_two,
      ← rpow_add (by positivity)]
    norm_num
  rw [mul_pow,mul_pow,price]
  linear_combination (8:ℝ)^4*B^2*(logScale N)^j*hw

end NonparametricBayes.AdaptiveCredibleBall
