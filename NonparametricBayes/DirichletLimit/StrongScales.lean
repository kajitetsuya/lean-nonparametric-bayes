/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.IteratedLogScale
public import NonparametricBayes.DirichletLimit.BridgeRates

/-! # The uniform strong approximation scale
GV (2017), Theorem 12.5, pp. 366–367, The iterated logarithm enters only through the empirical cdf argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

def fourth (x : ℝ) := √(√x)
def strongRate (n : ℕ) := √(log n)*fourth (loglog n) / fourth n

theorem fourth_eq {x : ℝ} (hx : 0 ≤ x) : fourth x = x^((1:ℝ)/4) := by
  rw [fourth,sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx]
  norm_num

theorem strongRate_eq {n : ℕ} (h : 1 ≤ loglog n) :
    strongRate n = (log n)^((1:ℝ)/2)*(log (log n))^((1:ℝ)/4)/(n:ℝ)^((1:ℝ)/4) := by
  rw [strongRate,fourth_eq (by linarith : 0 ≤ loglog n),fourth_eq (by positivity : 0 ≤ (n:ℝ)),
    sqrt_eq_rpow,loglog]

theorem fourth_ge {x : ℝ} (h : 1 ≤ x) : 1 ≤ fourth x := by
  simpa [fourth] using sqrt_le_sqrt (sqrt_le_sqrt h)

theorem strongRate_nonneg (n : ℕ) : 0 ≤ strongRate n := by unfold strongRate fourth;positivity

theorem coarse_rate_le {n : ℕ} (hn : 2 ≤ n) (h : 1 ≤ loglog n) :
    log n/√(n:ℝ) ≤ 2*strongRate n := by
  refine (log_quarter_le hn).trans ?_
  rw [strongRate,← mul_div_assoc,← mul_assoc,fourth_eq (by positivity : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (fourth_ge h))
    (by positivity)

theorem one_div_le_frequency {n : ℕ} (hn : 0 < n) (h : 1 ≤ loglog n) :
    1/(n:ℝ) ≤ frequency n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ √(loglog n) := by simpa using sqrt_le_sqrt h
  rw [frequency,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (sqrt_le_self_iff.mpr (Or.inr hp)).trans (le_mul_of_one_le_left (by positivity) h₁)

theorem chain_rate_le {n : ℕ} (hn : 0 < n) (h : 1 ≤ loglog n) {C : ℝ} (hc : 0 ≤ C) :
    68*√(log n)*√(C*frequency n+2/n) ≤ 68*√(C+2)*strongRate n := by
  have hh : C*frequency n+2/n ≤ (C+2)*frequency n := by
    rw [add_mul,show (2:ℝ)/n = 2*(1/n) by ring]
    linarith [one_div_le_frequency hn h]
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) (by positivity : 0 ≤ 68*√(log n))).trans_eq ?_
  rw [sqrt_mul (by positivity),frequency,sqrt_div (sqrt_nonneg _),strongRate]
  unfold fourth
  ring

theorem overhead_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : 2 ≤ n) (h₁ : 1 ≤ log n) (h₂ : 1 ≤ loglog n) :
    (a+b*log n)/√(n:ℝ) ≤ (a+b)*2*strongRate n := by
  have he : a+b*log n ≤ (a+b)*log n := by nlinarith
  refine (div_le_div_of_nonneg_right he (sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc,mul_assoc (a+b) 2]
  exact mul_le_mul_of_nonneg_left (coarse_rate_le hn h₂) (by positivity)

end NonparametricBayes.KieferCoupling
