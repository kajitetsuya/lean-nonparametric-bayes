/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DiagonalBlock

/-! # A diverging multiplier below the diagonal loss scale
Rosa, arXiv:2512.20503v1, Theorem 1. For p=1/4 and β=3/4 the squared radius in the
statement is n^(−3/4) times a diverging factor. The obstruction
occurs along fourth powers of the block size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open scoped Topology

def slow (n : ℕ) := (log n)^(1/4:ℝ)
def critical (n : ℕ) := (n:ℝ)^(-(3/8):ℝ)

theorem tendsto_slow : Tendsto slow atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem critical_sq {m : ℕ} (hm : 1 < m) :
    (slow (m^4)*critical (m^4))^2 = 2*√(log m)/(m:ℝ)^3 := by
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hl := log_pos hp
  have ht : 0 < (m:ℝ) := by linarith
  rw [slow,critical,Nat.cast_pow,log_pow]
  push_cast
  rw [mul_pow,← rpow_mul_natCast (by positivity : 0 ≤ 4*log m),
    show (1/4:ℝ)*((2:ℕ):ℝ) = 1/2 by norm_num,← sqrt_eq_rpow,sqrt_mul (by norm_num),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)],← rpow_natCast_mul ht.le,
    ← rpow_mul_natCast ht.le,show ((4:ℕ):ℝ)*(-(3/8:ℝ))*((2:ℕ):ℝ) = -((3:ℕ):ℝ) by norm_num,
    rpow_neg ht.le,rpow_natCast,div_eq_mul_inv]

theorem eventually_sq_slow_le_priceFloor {V : ℝ} (hv : 0 < V) :
    ∀ᶠ m : ℕ in atTop, (slow (m^4)*critical (m^4))^2 ≤ priceFloor m V := by
  let a := 3/64*unitCost V
  have ha : 0 < a := mul_pos (by norm_num) (unitCost_pos hv)
  have hh := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop (1:ℕ),hh.eventually (eventually_ge_atTop (2/a))] with m hm ht
  change 2/a ≤ √(log m) at ht
  rw [critical_sq hm]
  have hl := log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  have h : 2*√(log m) ≤ a*log m := by
    have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp ht) (sqrt_nonneg (log m))
    linarith [congrArg (fun z : ℝ => a*z) (sq_sqrt hl.le)]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^3)).trans_eq ?_
  unfold priceFloor a signalPrice
  field_simp

end NonparametricBayes.RidgeRegression
