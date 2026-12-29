/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapSignal

/-! # The likelihood information on a gapped sequence
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The first gap controls the head. The other gap is unnecessary for this upper bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

variable {k t : Seq} {β p a n B M ρ : ℝ}

theorem effective_le_sq_one (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 ≤ M) (ha : β ≤ a)
    {i : ℕ} (hi : effective β p n ≤ freq i) :
    effective β p n^(2*(a-β))*info k t n a i ≤
      M*(1+B)^2*deterministic k n β i := by
  let d := 2*(a-β)
  have hd : 0 ≤ d := by unfold d;linarith
  have h₀ := log_nonneg (freq_ge i)
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hu := zero_lt_one.trans_le (dimension_range_bounds hb.le h.1 hn).1
  have hl := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ freq i^d by positivity)
    (h.multiplier_mem_Ioc_zero (zero_lt_one.trans_le hn) a i).1.le) (tail_filter_le h hn hb hi a) 2
  refine (mul_le_mul (rpow_le_rpow hu.le hi hd)
    (info_le_freq h (zero_lt_one.trans_le hn) ht a i)
    (info_nonneg h (zero_lt_one.trans_le hn) t a i) (by positivity)).trans ?_
  unfold deterministic
  unfold d at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hm h₀)]

theorem info_le (h : mild k p B) (hn : 1 ≤ n) (_hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 ≤ M) (ha : β ≤ a)
    (hg : gap t ρ (effective β p n)) {i : ℕ} (hi : freq i < effective β p n) :
    info k t n a i ≤ if i < ⌊effective β p n/ρ⌋₊ then
      M*effective β p n^(2*(a-β))*log (effective β p n) else 0 := by
  have hu := zero_lt_one.trans_le hn
  have hx := zero_lt_one.trans_le (freq_ge i)
  split
  · refine (info_le_freq h hu ht a i).trans ?_
    have hl : deterministic k n a i ≤ log (effective β p n) := by
      obtain ⟨h₁,h₂⟩ := h.multiplier_mem_Ioc_zero hu a i
      exact (mul_le_of_le_one_right (log_nonneg (freq_ge i))
        (show multiplier k n a i^2 ≤ 1 by nlinarith)).trans (log_le_log hx hi.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hx.le hi.le (by linarith)) hm) hl
      (mul_nonneg (log_nonneg (freq_ge i)) (sq_nonneg _))
      (by have := hx.trans hi;positivity)
  rename_i h'
  have he : effective β p n/ρ ≤ freq i :=
    (Nat.lt_floor_add_one _).le.trans (by unfold freq;gcongr;omega)
  simp [info,signal,hg i he hi]

def headCap (M β p n ρ a : ℝ) (i : ℕ) :=
  if i < ⌊effective β p n/ρ⌋₊ then M*effective β p n^(2*(a-β))*log (effective β p n) else 0

theorem info_le_headCap (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 ≤ M) (ha : β ≤ a)
    (hg : gap t ρ (effective β p n)) (i : ℕ) :
    info k t n a i ≤ headCap M β p n ρ a i +
      (M*(1+B)^2/effective β p n^(2*(a-β)))*deterministic k n β i := by
  have hu := (dimension_range_bounds hb.le h.1 hn).1
  have hp := zero_lt_one.trans_le hu
  have hl := log_nonneg (freq_ge i)
  have he := log_nonneg hu
  rcases lt_or_ge (freq i) (effective β p n) with hi|hi
  · exact (info_le h hn hb ht hm ha hg hi).trans
      (le_add_of_nonneg_right (by unfold deterministic;positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold headCap;split <;> positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact effective_le_sq_one h hn hb ht hm ha hi

end NonparametricBayes.AdaptiveCredibleBall
