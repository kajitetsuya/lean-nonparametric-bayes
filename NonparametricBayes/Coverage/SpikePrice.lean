/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikePolished

/-! # Marginal likelihood cost of the polished example
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. On the head the residual multiplier is at most the squared frequency ratio. The spike costs at most its own energy.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective freq freq_ge)
open Finset

variable {A n W : ℝ}

theorem direct_filter_le (hn : 1 ≤ n) (ha : 1 ≤ A) {i : ℕ} (hi : freq i ≤ effective A 0 n) :
    1-multiplier direct n A i ≤ (freq i / effective A 0 n)^2 := by
  have hp := zero_lt_one.trans_le hn
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hd := hx.trans_le hi
  have hh := rpow_le_rpow_of_exponent_ge (div_pos hx hd)
    ((div_le_one hd).mpr hi) (show 2 ≤ degree A 0 by unfold degree;linarith)
  rw [div_rpow hx.le hd.le,effective_rpow_eq (zero_le_one.trans ha) le_rfl hp,rpow_two] at hh
  rw [one_sub_multiplier_eq_multiplier direct_mild hp]
  refine le_trans (mul_le_of_le_one_left
    (div_nonneg (precision_pos direct_mild.ne_zero A i).le hp.le)
    (direct_mild.multiplier_mem_Ioc_zero hp A i).2) ?_
  simpa [precision,degree,direct,show 1+2*A=2*A+1 by ring] using hh

theorem head_price_le (hn : 1 ≤ n) (ha : 1 ≤ A) (hw : 0 < W)
    (hd : 12 ≤ effective A 0 n) (i : ℕ) :
    let d := effective A 0 n
    (1-multiplier direct n A i)*spikeHead d W i ≤
      if i < ⌊d⌋₊ then W/d else 0 := by
  intro d
  have hp : 0 < d := by unfold d;linarith
  unfold spikeHead
  split
  · rename_i h
    have hs : i+1 ≤ ⌊d⌋₊ := Nat.le_floor (by push_cast;exact h.2)
    rw [ite_eq_left (show i < ⌊d⌋₊ by omega)]
    have hx := zero_lt_one.trans_le (freq_ge i)
    refine (mul_le_mul_of_nonneg_right (direct_filter_le hn ha h.2)
      (show 0 ≤ W*d/freq i^2 by positivity)).trans_eq ?_
    change (freq i / d)^2*(W*d/freq i^2) = W/d
    field_simp
  rw [mul_zero]
  split <;> positivity

theorem penalty_le_two_mul (hn : 1 ≤ n) (ha : 1 ≤ A) (hw : 0 < W)
    (hd : 12 ≤ effective A 0 n) (J : ℕ) :
    penalty (spikeTruth (effective A 0 n) W) n J A ≤ 2*W := by
  let d := effective A 0 n
  have hp : 0 < d := by unfold d;linarith
  have h (i) : (1-multiplier direct n A i)*spikeTruth d W i^2 ≤
      (if i < ⌊d⌋₊ then W/d else 0)+(if i = lastSite d then W else 0) := by
    rw [sq_spikeTruth_eq_spikeHead hd hw,mul_add]
    refine add_le_add (head_price_le hn ha hw hd i) ?_
    exact mul_le_of_le_one_left (by split <;> positivity)
      (sub_le_self _ (direct_mild.multiplier_mem_Ioc_zero (zero_lt_one.trans_le hn) A i).1.le)
  have hh := Finset.sum_le_sum (s := range J) (fun i _ => h i)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Finset.sum_ite_eq'] at hh
  have hc : (((range J).filter fun i => i < ⌊d⌋₊).card:ℝ) ≤ d := by
    refine le_trans ?_ (Nat.floor_le hp.le)
    exact_mod_cast (show ((range J).filter fun i => i < ⌊d⌋₊).card ≤ ⌊d⌋₊ by
      simpa using Finset.card_le_card (show (range J).filter (fun i => i < ⌊d⌋₊)
        ⊆ range ⌊d⌋₊ from fun i hi => mem_range.mpr (mem_filter.mp hi).2))
  have he := mul_le_mul_of_nonneg_right hc (div_pos hw hp).le
  rw [mul_div_cancel₀ _ hp.ne'] at he
  refine hh.trans ?_
  split <;> linarith

end NonparametricBayes.AdaptiveCredibleBall
