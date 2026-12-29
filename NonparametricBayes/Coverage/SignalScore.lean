/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreProbability
public import NonparametricBayes.Coverage.RegularEvent

/-! # Pairwise bounds before passing to the infinite score
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorems 3.1 and 3.6, PDF pp. 7–8 and 12. Lower and upper brackets use opposite signed residuals. The dimension factor restores the score to its original scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise Finset
variable {k t z : Seq} {p B n a : ℝ}

def info (k t : Seq) (n a : ℝ) (i : ℕ) :=
  logWidth k n a i * signal k t n i^2

def infoSum (k t : Seq) (n a : ℝ) (m : ℕ) := ∑ i ∈ range m, info k t n a i

theorem info_nonneg (h : mild k p B) (hn : 0 < n) (t : Seq) (a : ℝ) (i : ℕ) :
    0 ≤ info k t n a i :=
      mul_nonneg (logWidth_nonneg_and_logWidth_le_log_freq h hn a i).1 (sq_nonneg _)

theorem info_mono (h : mild k p B) (hn : 0 < n) (t : Seq) (a : ℝ) :
    Monotone (infoSum k t n a) :=
  fun _ _ he => sum_le_sum_of_subset_of_nonneg (range_mono he) (fun i _ _ => info_nonneg h hn t a i)

theorem slope_eq_deterministic (h : mild k p B) (hn : 0 < n) (t z : Seq) (a : ℝ) (i : ℕ) :
    slope k n (readings k t n z) a i =
      deterministic k n a i-logWidth k n a i*((z i+signal k t n i)^2-1) := by
  rw [slope,sq_readings_eq _ _ _ hn,deterministic,logWidth,width,shrink_eq h.ne_zero hn]
  ring

theorem prefixSum_le (h : mild k p B) (hn : 0 < n) (t z : Seq) (a : ℝ) (m : ℕ) :
    prefixSum (slope k n (readings k t n z) a) m ≤
      (∑ i ∈ range m, deterministic k n a i) - infoSum k t n a m/4 -
        effective a p n * noisy k n p false (signal k t n) m a z := by
  have hx : 0 < effective a p n := by unfold effective;positivity
  rw [prefixSum,infoSum,noisy,fluctuation,Finset.sum_div,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [slope_eq_deterministic h hn,info,unitWeight,← mul_assoc (effective a p n) _ _,
      mul_div_cancel₀ _ hx.ne']
  linarith only [mul_le_mul_of_nonneg_left (bracket_bounds (signal k t n i) (z i)).1
    (logWidth_nonneg_and_logWidth_le_log_freq h hn a i).1]

theorem sum_range_le_prefixSum (h : mild k p B) (hn : 0 < n) (t z : Seq) (a : ℝ) (m : ℕ) :
    (∑ i ∈ range m, deterministic k n a i) - 3*infoSum k t n a m -
        effective a p n * noisy k n p true (signal k t n) m a z ≤
    prefixSum (slope k n (readings k t n z) a) m := by
  have hx : 0 < effective a p n := by unfold effective;positivity
  rw [prefixSum,infoSum,noisy,fluctuation,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [slope_eq_deterministic h hn,info,unitWeight,← mul_assoc (effective a p n) _ _,
      mul_div_cancel₀ _ hx.ne']
  linarith only [mul_le_mul_of_nonneg_left (bracket_bounds (signal k t n i) (z i)).2
    (logWidth_nonneg_and_logWidth_le_log_freq h hn a i).1]

end NonparametricBayes.AdaptiveCredibleBall
