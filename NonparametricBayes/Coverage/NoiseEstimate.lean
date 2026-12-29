/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.VarianceProfile
public import NonparametricBayes.Coverage.RegularEvent

/-! # Sampling fluctuations uniformly over resolutions
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. A decreasing weight envelope provides a simultaneous bound on every partial squared norm for a single draw of the observation noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset
variable {k t z : Seq} {a n p B : ℝ} {K : ℕ}

def randomPart (k z : Seq) (n a : ℝ) (i : ℕ) :=
  multiplier k n a i * ((√n)⁻¹*z i/k i)

theorem sq_randomPart_eq_multiplier (k z : Seq) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    randomPart k z n a i ^ 2 = multiplier k n a i*(variance k n a i:ℝ)*z i^2 := by
  rw [randomPart,variance_eq k hn,mul_pow,div_pow,mul_pow,inv_pow,sq_sqrt hn.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rate_pos (a p : ℝ) (hn : 0 < n) : 0 < rateSq a p n := by
  unfold rateSq effective;positivity

theorem multiplier_mul_variance_le_rateSq (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (i : ℕ) :
    multiplier k n a i*(variance k n a i:ℝ) ≤
      B*(rateSq a p n/effective a p n)*decay (effective a p n) i := by
  have hu := zero_lt_one.trans_le hn
  have hp := zero_lt_one.trans_le (dimension_range_bounds ha h.1 hn).1
  have hq := zero_lt_one.trans_le (freq_ge i)
  have hb := h.pos
  have hr := rate_pos a p hu
  rw [decay]
  split
  · rename_i hi
    rw [mul_one]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (h.multiplier_mem_Ioc_zero hu a i).2).trans
      (variance_head_le h hu ha hi)
  rename_i hi
  have he := le_of_not_ge hi
  have hx : (effective a p n/freq i)^2 ≤ (effective a p n/freq i)^(3/2:ℝ) := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hq).mpr he) (by norm_num)
  refine (mul_le_mul (h.multiplier_le_effective hu ha he) (variance_tail_le k hu ha h.1 he)
    (variance k n a i).coe_nonneg (by positivity)).trans ?_
  exact le_trans (by apply le_of_eq;ring)
    (mul_le_mul_of_nonneg_left hx (show 0 ≤ B*(rateSq a p n/effective a p n) by positivity))

theorem sum_range_le_rateSq (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hz : z ∈ balanced K) (he : (K:ℝ) ≤ effective a p n) (m : ℕ) :
    ∑ i ∈ range m, randomPart k z n a i^2 ≤ 8*B*rateSq a p n := by
  have hx := (dimension_range_bounds ha h.1 hn).1
  have hp := zero_lt_one.trans_le hx
  have hu := zero_lt_one.trans_le hn
  have hb := h.pos
  have hr := rate_pos a p hu
  have hh := mul_le_mul_of_nonneg_left (noise_decay_le hx he hz m)
    (show 0 ≤ B*(rateSq a p n/effective a p n) by positivity)
  rw [Finset.mul_sum] at hh
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hh.trans_eq (by field_simp))
  rw [sq_randomPart_eq_multiplier _ _ hu,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (multiplier_mul_variance_le_rateSq h hn ha i) (sq_nonneg _)

end NonparametricBayes.AdaptiveCredibleBall
