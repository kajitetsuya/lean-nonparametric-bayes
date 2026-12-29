/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreSandwich
public import NonparametricBayes.Coverage.AdaptiveChoice

/-! # Information at a maximizing smoothness
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. A bound on every finite signal prefix holds at every positive maximizer, including the upper endpoint. A converse comparison drives the gap example of Theorem 3.1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t z : Seq} {p B n a A b : ℝ}

def upperPrice (B : ℝ) := 4*(8*price B+tolerance B)

theorem upper_pos (hB : 1 ≤ B) : 0 < upperPrice B := by
  have := tolerance_pos hB
  unfold upperPrice price
  positivity

theorem infoSum_le_upperPrice (h : mild k p B) (hn : 1 ≤ n) (hz : z ∈ goodScore k t n p B A)
    (hm : maximizes k n A (readings k t n z) a) (ha : 0 < a)
    (hl : 1 ≤ log (effective a p n)) (m : ℕ) :
    infoSum k t n a m ≤ upperPrice B*effective a p n*log (effective a p n) := by
  have hx := score_nonneg h.ne_zero (zero_lt_one.trans_le hn) hz.1 hm ha
  have hu := score_le_price h hn hm.1 hz hl m
  have he : 0 < effective a p n := zero_lt_one.trans_le (dimension_range_bounds ha.le h.1 hn).1
  have hh := mul_le_mul_of_nonneg_left hl (mul_pos he (tolerance_pos h.2.1)).le
  unfold upperPrice
  linarith only [hx,hu,hh]

theorem forced_smoothness_le (h : mild k p B) (hn : 1 ≤ n) (hz : z ∈ goodScore k t n p B b)
    (hm : maximizes k n A (readings k t n z) a) (hb : b ∈ Icc (0:ℝ) A)
    (he : ∀ u ∈ Ioo (0:ℝ) b, 4 ≤ effective u p n ∧ 1 ≤ log (effective u p n))
    (hi : ∀ u ∈ Ioo (0:ℝ) b, ∀ m,
      infoSum k t n u m ≤ tolerance B/4*effective u p n*log (effective u p n)) :
    b ≤ a := by
  refine maximum_ge h.ne_zero (zero_lt_one.trans_le hn) hz.1 hm hb fun u hu => ?_
  have hl := effective_le_score h hn (show u ∈ Icc (0:ℝ) b from ⟨hu.1.le,hu.2.le⟩) hz
    (he u hu).1 (hi u hu)
  have hp := mul_pos (tolerance_pos h.2.1) (show 0 < effective u p n by linarith [(he u hu).1])
  have hd := mul_le_mul_of_nonneg_left (he u hu).2 hp.le
  unfold tolerance at hl hp hd
  linarith only [hp,hd,hl]

end NonparametricBayes.AdaptiveCredibleBall
