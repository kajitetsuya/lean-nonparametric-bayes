/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DiagonalVariance
public import Mathlib.Analysis.PSeries

/-! # Summability of the diagonal design and log-weighted alternatives
Rosa, arXiv:2512.20503v1, Theorem 1, Assumptions 1–4. The same spectral scale controls
a reference measure and the marginal exponential moment in the
heteroscedastic experiment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

def inflation (j : ℕ) := log (scale j)
def heavyLoss (j : ℕ) := mass j * inflation j
def expBudget (j : ℕ) := mass j * exp (inflation j/8)

theorem scale_gt (j : ℕ) : 1 < scale j := by
  unfold scale
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem inflation_pos (j : ℕ) : 0 < inflation j := log_pos (scale_gt j)
theorem heavyLoss_pos (j : ℕ) : 0 < heavyLoss j := mul_pos (mass_pos j) (inflation_pos j)

theorem expBudget_eq (j : ℕ) : expBudget j = 1/(scale j)^(7/8:ℝ) := by
  have hp := scale_pos j
  unfold expBudget inflation mass
  have hh : 1/scale j = exp (-log (scale j)) := by rw [exp_neg,exp_log hp,one_div]
  rw [hh,rpow_def_of_pos hp,one_div,← exp_neg,← exp_add]
  congr 1
  ring

theorem expBudget_summable : Summable expBudget := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (7/4)).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => by rw [expBudget_eq];have := scale_pos j;positivity) (fun j => ?_) h
  rw [expBudget_eq,abs_of_nonneg (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have he := rpow_le_rpow (sq_nonneg ((j:ℝ)+1)) (scale_bounds j).1
    (by norm_num : (0:ℝ) ≤ 7/8)
  rw [← rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(7/8:ℝ) = 7/4 by norm_num] at he
  exact he

theorem heavyLoss_summable : Summable heavyLoss := by
  refine Summable.of_nonneg_of_le (fun j => (heavyLoss_pos j).le) (fun j => ?_)
    (expBudget_summable.mul_left 8)
  unfold expBudget heavyLoss
  have he := add_one_le_exp (inflation j/8)
  linarith [mul_le_mul_of_nonneg_left he (mass_pos j).le,mass_pos j]

theorem hasSum_mass : HasSum mass 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (mass_pos j).le)]
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  have hh (j : ℕ) : mass j = 1/(j+1:ℝ)-1/((j+1:ℕ)+1:ℝ) := by
    unfold mass scale
    push_cast
    field_simp
    ring
  simp_rw [hh]
  rw [Finset.sum_range_sub' (fun j : ℕ => 1/(j+1:ℝ))]
  norm_num

end NonparametricBayes.RidgeRegression
