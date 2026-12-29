/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.NoiseWeights
public import NonparametricBayes.Coverage.AdaptiveRegion

/-! # Posterior and sampling variances on both sides of the cut
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.4), (3.1)–(3.2), pp. 5–7. The sampling coefficient has one additional shrinkage factor. This permits a summable envelope through α=0.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k : Seq} {a n p B : ℝ} {i : ℕ}

def noisePrice (p B : ℝ) := 1/((1+B)*B*2^(2*p))

theorem noisePrice_pos (p : ℝ) (hb : 0 < B) : 0 < noisePrice p B := by
  unfold noisePrice;positivity

theorem rateSq_div_effective_eq_effective (a p : ℝ) (hn : 0 < n) :
    rateSq a p n/effective a p n = (effective a p n)^(2*p)/n := by
  have hx : 0 < effective a p n := by unfold effective;positivity
  rw [rateSq,rpow_add hx,rpow_one]
  field_simp

theorem rateSq_div_effective_eq_effective_rpow (ha : 0 ≤ a) (hp : 0 ≤ p) (hn : 0 < n) :
    rateSq a p n/effective a p n = (effective a p n)^(-(1+2*a)) := by
  have hx : 0 < effective a p n := by unfold effective;positivity
  rw [rate_eq ha hp hn,show -(1+2*a) = -2*a-1 by ring,rpow_sub_one hx.ne']

theorem variance_head_le (h : mild k p B) (hn : 0 < n) (_ha : 0 ≤ a)
    (hi : freq i ≤ effective a p n) :
    (variance k n a i:ℝ) ≤ B*(rateSq a p n/effective a p n) := by
  have hk := h.ne_zero i
  have hh := (h.multiplier_mem_Ioc_zero hn a i).2
  have he := (h.inverse i).2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans (freq_ge _)) hi (by linarith [h.1])) h.pos.le)
  rw [variance_eq k hn,rateSq_div_effective_eq_effective a p hn,← mul_div_assoc,mul_comm n (k i^2),
      ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hh (sq_nonneg _)).trans
    (by rw [one_div];exact he)) hn.le

theorem noisePrice_mul_rateSq_le_variance (h : mild k p B) (hn : 0 < n) (ha : 0 ≤ a)
    (hi : freq i ≤ effective a p n) (hl : effective a p n/2 ≤ freq i) :
    noisePrice p B*(rateSq a p n/effective a p n) ≤ (variance k n a i:ℝ) := by
  have hb := h.pos
  have ht : 0 < effective a p n := by unfold effective;positivity
  have hx := rpow_le_rpow (by positivity) hl (show 0 ≤ 2*p by linarith [h.1])
  rw [div_rpow ht.le zero_le_two] at hx
  have hh := (div_le_div_of_nonneg_right hx hb.le).trans (h.inverse i).1
  have hu :=
      mul_le_mul (h.one_le_multiplier hn ha hi) hh (by positivity)
        (h.multiplier_mem_Ioc_zero hn a i).1.le
  rw [variance_eq k hn,rateSq_div_effective_eq_effective a p hn,mul_comm n (k i^2),← div_div,
      div_eq_mul_inv (multiplier _ _ _ _)]
  exact le_trans (by unfold noisePrice;apply le_of_eq;field_simp) (div_le_div_of_nonneg_right hu hn.le)

theorem variance_tail_le (k : Seq) (hn : 0 < n) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hi : effective a p n ≤ freq i) :
    (variance k n a i:ℝ) ≤ (rateSq a p n/effective a p n)*(effective a p n/freq i) := by
  have hx : 0 < effective a p n := by unfold effective;positivity
  refine le_trans (show (variance k n a i:ℝ) ≤ prior a i from variance_le _ _ _ _) ?_
  rw [prior_coe,rateSq_div_effective_eq_effective_rpow ha hp hn,show -(1+2*a) = -2*a-1 by ring,
    rpow_sub_one (zero_lt_one.trans_le (freq_ge i)).ne',rpow_sub_one hx.ne',
    ← mul_div_assoc,div_mul_cancel₀ _ hx.ne']
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hx hi (by linarith))
    (zero_le_one.trans (freq_ge i))

end NonparametricBayes.AdaptiveCredibleBall
