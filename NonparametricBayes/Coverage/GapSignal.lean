/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapGeometry

/-! # Signal bounds before and after the truth regularity
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8 and proof pp. 31–33. Above the truth cut the changed shrinkage pays for the excess power of the coefficient envelope.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

variable {k t : Seq} {β p a n B M : ℝ} {i : ℕ}

theorem info_le_freq (h : mild k p B) (hn : 0 < n) (ht : rectangle β M t)
    (a : ℝ) (i : ℕ) :
    info k t n a i ≤ M*(freq i)^(2*(a-β))*deterministic k n a i := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hl := log_nonneg (freq_ge i)
  rw [info_eq h hn,deterministic,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht i) (sq_nonneg _))
    (by positivity : 0 ≤ log (freq i)*(freq i)^(1+2*a))).trans_eq ?_
  have he : (freq i)^(2*(a-β)) = (freq i)^(1+2*a)*(prior β i:ℝ) := by
    rw [prior_coe,← rpow_add hx];congr 1;ring
  rw [he];ring

theorem infoSum_le_price (h : mild k p B) (hn : 1 ≤ n) (ht : rectangle β M t)
    (hm : 0 ≤ M) (ha : a ∈ Icc (0:ℝ) β) (hl : 1 ≤ log (effective a p n)) (m : ℕ) :
    infoSum k t n a m ≤ M*(8*price B)*effective a p n*log (effective a p n) := by
  have hu (i) : info k t n a i ≤ M*deterministic k n a i := by
    have hh := rpow_le_one_of_one_le_of_nonpos (freq_ge i)
      (show 2*(a-β) ≤ 0 by linarith [ha.2])
    exact (info_le_freq h (zero_lt_one.trans_le hn) ht a i).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm hh)
        (mul_nonneg (log_nonneg (freq_ge _)) (sq_nonneg _)))
  have hh := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hu i)
  rw [← Finset.mul_sum] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (deterministic_le h hn ha.1 m hl) hm)).trans_eq
    (by ring)

theorem precision_ratio_eq (k : Seq) (a β : ℝ) (i : ℕ) :
    precision k a i = freq i^(2*(a-β))*precision k β i := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  rw [precision,precision,← mul_div_assoc,← rpow_add hx,
    show 2*(a-β)+(1+2*β) = 1+2*a by ring]

theorem tail_filter_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hi : effective β p n ≤ freq i) (a : ℝ) :
    freq i^(2*(a-β))*multiplier k n a i ≤ (1+B)*multiplier k n β i := by
  have hp := zero_lt_one.trans_le hn
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hh := precision_pos h.ne_zero β i
  have hu : n ≤ B*precision k β i := by
    have ht := (h.odds_bounds hp β i).2
    rw [odds_eq_precision h.ne_zero] at ht
    have he := (effective_rpow_eq hb.le h.1 hp).symm.trans_le
      (rpow_le_rpow (zero_le_one.trans (dimension_range_bounds hb.le h.1 hn).1) hi
        (zero_le_one.trans (one_le_degree hb.le h.1)))
    exact (div_le_iff₀ hh).mp (ht.trans
      (mul_le_of_le_one_right h.pos.le ((div_le_one (by positivity)).mpr he)))
  have hz := h.pos
  rw [multiplier_eq h.ne_zero hp,multiplier_eq h.ne_zero hp,precision_ratio_eq k a β,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ freq i^(2*(a-β))*n by positivity),
    show 0 ≤ (1+B)*n^2 by positivity]

end NonparametricBayes.AdaptiveCredibleBall
