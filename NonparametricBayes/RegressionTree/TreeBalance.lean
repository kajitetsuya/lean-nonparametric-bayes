/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ForestMetrics

/-! # Tree resolution versus statistical price
Jeong and Ročková, arXiv:2008.06620v5, Equation (7) and Theorem 1. Write D for the product of the
Hölder bound and dimension, z for R log n / n, and a for the
harmonic mean smoothness divided by dimension. No assumption
that the ideal depth is positive or attainable is implicit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

def idealSize (D z a : ℝ) := (D^2/z)^((2*a+1)⁻¹)
def balancedRate (D z a : ℝ) := D^((2*a+1)⁻¹) * z^(a/(2*a+1))

variable {D z a : ℝ}

theorem idealSize_rpow_eq_balancedRate (hD : 0 < D) (hz : 0 < z) (ha : 0 < a) :
    D * idealSize D z a ^ (-a) = balancedRate D z a := by
  unfold balancedRate idealSize
  apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
    (by exact Set.mem_Ioi.mpr (by positivity))
  rw [log_mul hD.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_rpow (by positivity),log_div (by positivity) hz.ne',
    log_pow,log_rpow hD,log_rpow hz]
  push_cast
  field_simp
  ring

theorem idealSize_eq_sq_balancedRate (hD : 0 < D) (hz : 0 < z) (ha : 0 < a) :
    z * idealSize D z a = balancedRate D z a ^ 2 := by
  unfold balancedRate idealSize
  apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
    (by exact Set.mem_Ioi.mpr (by positivity))
  rw [log_mul hz.ne' (by positivity),log_rpow (by positivity),log_div (by positivity) hz.ne',
    log_pow,log_pow,log_mul (by positivity) (by positivity),log_rpow hD,log_rpow hz]
  push_cast
  field_simp
  ring

theorem two_rpow_le_balancedRate_and_two_pow_le (hD : 0 < D) (hz : 0 < z) (ha : 0 < a) {L : ℕ}
    (hl : idealSize D z a ≤ (2:ℝ)^L) (hu : (2:ℝ)^L ≤ 2*idealSize D z a) :
    D * (2:ℝ)^(-(L*a)) ≤ balancedRate D z a ∧
    z * (2:ℝ)^L ≤ 2 * balancedRate D z a ^ 2 := by
  constructor
  · rw [← idealSize_rpow_eq_balancedRate hD hz ha,← mul_neg,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by unfold idealSize;positivity) hl (neg_nonpos.mpr ha.le)) hD.le
  rw [← idealSize_eq_sq_balancedRate hD hz ha]
  linarith [mul_le_mul_of_nonneg_left hu hz.le]

end NonparametricBayes.RegressionTree
