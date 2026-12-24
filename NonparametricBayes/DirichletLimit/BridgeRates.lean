/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.UniformBridge

/-! # Universal constants for both conditional thresholds
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Reduce both thresholds to the sharper grid estimate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

def logCost := (123520:ℝ)/log 2
def baseCost := 2*log 2
def singleRate := (1:ℝ)/24708
def jointRate := log 2/24708

theorem logCost_pos : 0 < logCost := by
  unfold logCost
  exact div_pos (by norm_num) (log_pos (by norm_num))

theorem baseCost_pos : 0 < baseCost := by
  unfold baseCost
  exact mul_pos (by norm_num) (log_pos (by norm_num))

theorem jointRate_pos : 0 < jointRate := by
  unfold jointRate
  exact div_pos (log_pos (by norm_num)) (by norm_num)

theorem price_eq (a : ℝ) (n : ℕ) (y : ℝ) :
    price a n y = baseCost*a+logCost*log n+12354*y := by
  unfold price rankPrice baseCost logCost
  ring

theorem single_threshold {n : ℕ} (hn : 2 ≤ n) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    price a n (singleRate*x)/√n < ((baseCost+logCost)*(log n+a)+x)/√n := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [price_eq,singleRate]
  linarith [mul_pos baseCost_pos (log_pos hp),mul_nonneg logCost_pos.le ha]

theorem quarter_identity {n : ℕ} :
    √(√(n:ℝ)) = (n:ℝ)^((1:ℝ)/4) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (by positivity)]
  norm_num

theorem log_quarter {n : ℕ} (hn : 2 ≤ n) :
    log n / √(n:ℝ) ≤ 2*√(log n)/(n:ℝ)^((1:ℝ)/4) := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hx := log_pos hp
  have ht : log n ≤ 2*√(n:ℝ) := by
    have h := log_le_sub_one_of_pos (show 0 < √(n:ℝ) by positivity)
    rw [log_sqrt (by positivity)] at h
    linarith
  have he : √(log n) ≤ 2*√(√(n:ℝ)) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith [sqrt_nonneg (n:ℝ)]
  have hj : log n ≤ 2*√(log n)*√(√(n:ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg (log n)),sq_sqrt hx.le]
  rw [← quarter_identity (n := n),div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hj (sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc,← sq,sq_sqrt (sqrt_nonneg _)]

theorem joint_threshold {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    price a n (jointRate*x)/√n <
      (baseCost*a+x*log n)/√n + 2*logCost*√(log n)*x^((3:ℝ)/4)/(n:ℝ)^((1:ℝ)/4) := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp := log_pos (show 1 < (2:ℝ) by norm_num)
  have ht := log_le_log (by norm_num : (0:ℝ) < 2) h₂
  have he : 12354*(jointRate*x) < x*log n := by
    unfold jointRate
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ x by linarith)]
  have hl : logCost*log n/√(n:ℝ) ≤ 2*logCost*√(log n)*x^((3:ℝ)/4)/(n:ℝ)^((1:ℝ)/4) := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (log_quarter hn) logCost_pos.le).trans ?_
    rw [← mul_div_assoc,← mul_assoc,mul_comm logCost]
    have hlog := logCost_pos
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_rpow hx (by norm_num))) (by positivity)
  rw [price_eq,show baseCost*a+logCost*log n+12354*(jointRate*x) =
    (baseCost*a+12354*(jointRate*x))+logCost*log n by ring,add_div]
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (add_lt_add_right he _) (by positivity)) hl

end NonparametricBayes.KieferCoupling
