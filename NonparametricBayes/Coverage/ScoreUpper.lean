/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreBlocks

/-! # Uniform upper bounds for the diagonal score
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. The same finite-prefix estimates apply to the variances of the score and its derivative.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset

variable {k : Seq} {n a p B : ℝ}

theorem moment_price_le (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (i : ℕ)
    {j : ℕ} (hj : j ≤ 4) :
    logScale (freq i)^j * multiplier k n a i^2 ≤
    price B * logScale (effective a p n)^j * decay (effective a p n) i := by
  have hp := zero_lt_one.trans_le hn
  obtain ⟨hl,hu⟩ := h.multiplier_mem_Ioc_zero hp a i
  exact profile_le (dimension_range_bounds ha h.1 hn).1 h.2.1 (freq_ge i)
    hl.le hu (fun hi => h.multiplier_le_effective hp ha hi) hj

theorem sum_price_le (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (m : ℕ)
    {j : ℕ} (hj : j ≤ 4) :
    ∑ i ∈ range m, logScale (freq i)^j * multiplier k n a i^2 ≤
      price B * logScale (effective a p n)^j * (4*effective a p n) := by
  have he := (dimension_range_bounds ha h.1 hn).1
  have hx := zero_lt_one.trans_le (one_le_logScale he)
  refine (sum_le_sum (fun i _ => moment_price_le h hn ha i hj)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_sum_le he m) (by unfold price;positivity)

theorem deterministic_le (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (m : ℕ)
    (he : 1 ≤ log (effective a p n)) :
    ∑ i ∈ range m, deterministic k n a i ≤ 8*price B*effective a p n*log (effective a p n) := by
  have hu := sum_price_le h hn ha m (by decide : 1 ≤ 4)
  simp only [pow_one,logScale] at hu
  have hh : ∑ i ∈ range m, deterministic k n a i ≤
      ∑ i ∈ range m, (1+log (freq i))*multiplier k n a i^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  have hp : 0 ≤ price B*effective a p n :=
    mul_nonneg (by unfold price;positivity) (zero_le_one.trans (dimension_range_bounds ha h.1 hn).1)
  linarith only [hh,hu,mul_le_mul_of_nonneg_left he hp]

def logWidth (k : Seq) (n a : ℝ) (i : ℕ) :=
  log (freq i)*width (odds k n a i)

theorem width_nonneg_and_width_le_shrink {u : ℝ} (hu : 0 ≤ u) : 0 ≤ width u ∧ width u ≤
    shrink u := by
  obtain ⟨h₀,h₁,_⟩ := shrink_range hu
  exact ⟨mul_nonneg h₀ (sub_nonneg.mpr h₁.le),
    mul_le_of_le_one_right h₀ (sub_le_self _ h₀)⟩

theorem logWidth_nonneg_and_logWidth_le_log_freq (h : mild k p B) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    0 ≤ logWidth k n a i ∧ logWidth k n a i ≤ log (freq i)*multiplier k n a i := by
  have hh := width_nonneg_and_width_le_shrink (odds_pos h.ne_zero hn a i).le
  have hl := log_nonneg (freq_ge i)
  rw [← shrink_eq h.ne_zero hn]
  exact ⟨mul_nonneg hl hh.1,mul_le_mul_of_nonneg_left hh.2 hl⟩

end NonparametricBayes.AdaptiveCredibleBall
