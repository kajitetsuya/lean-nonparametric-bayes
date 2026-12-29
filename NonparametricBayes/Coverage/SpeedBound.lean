/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreWeights

/-! # Uniform pointwise bounds on the score and its derivative
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12 and proof pp. 19–26. The derivative of the normalizing dimension contributes an extra log precision.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k : Seq} {n a p B : ℝ}

def major (k : Seq) (n p a : ℝ) (i : ℕ) :=
  4*logScale n*logScale (freq i)^2*multiplier k n a i/effective a p n

theorem abs_velocity_le_logScale (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (i : ℕ) :
    |velocity k n p a i| ≤ 4*logScale n*logScale (freq i) := by
  have hx := zero_lt_one.trans_le hn
  have hd := one_le_degree ha h.1
  have hl := log_nonneg (freq_ge i)
  have hm := log_nonneg hn
  obtain ⟨hu,hv,_⟩ := shrink_range (odds_pos h.ne_zero hx a i).le
  have hh : |1-2*shrink (odds k n a i)| ≤ 1 := by
    rw [abs_le];constructor <;> linarith
  have hs : 2*log n/(degree a p)^2 ≤ 2*log n :=
    div_le_self (by positivity) (one_le_pow₀ hd)
  unfold velocity logScale
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 2*log n/degree a p^2 by positivity),abs_mul,
    abs_mul,abs_neg,abs_of_nonneg two_pos.le,abs_of_nonneg hl]
  nlinarith only [hm,hl,mul_nonneg hm hl,hs,
    mul_le_mul_of_nonneg_left hh hl]

theorem speed_bound (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (i : ℕ) :
    |unitWeight k n p a i| ≤ major k n p a i ∧
    |speed k n p a i| ≤ major k n p a i := by
  have hp := zero_lt_one.trans_le hn
  have hx : 0 < effective a p n := by unfold effective;positivity
  have hl := one_le_logScale (freq_ge i)
  have hs := one_le_logScale hn
  obtain ⟨hw,hu⟩ := logWidth_nonneg_and_logWidth_le_log_freq h hp a i
  have hm := (h.multiplier_mem_Ioc_zero hp a i).1
  have hb : |unitWeight k n p a i| ≤ logScale (freq i)*multiplier k n a i/effective a p n := by
    rw [unitWeight,abs_of_nonneg (div_nonneg hw hx.le)]
    exact div_le_div_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hm.le)) hx.le
  have hd : 1 ≤ 4*logScale n*logScale (freq i) := by nlinarith
  have he : 4*logScale n*logScale (freq i) * |unitWeight k n p a i| ≤ major k n p a i := by
    refine (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hd)).trans_eq ?_
    unfold major
    ring
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hd).trans he,?_⟩
  rw [speed,abs_mul]
  exact (mul_le_mul_of_nonneg_right (abs_velocity_le_logScale h hn ha i) (abs_nonneg _)).trans he

end NonparametricBayes.AdaptiveCredibleBall
