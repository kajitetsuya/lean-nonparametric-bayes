/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LowCoverage

/-! # How far the selected smoothness must move across a gap
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8 and proof pp. 31–33. Write T for the truth dimension and N for the dimension at the tested regularity. The gap condition only needs frequencies below T.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

def liftBy (β ρ T : ℝ) := β + log ρ/(4*log T)

def gap (t : Seq) (ρ T : ℝ) := ∀ i, T/ρ ≤ freq i → freq i < T → t i = 0

def span (β p : ℝ) := (1+2*p)/(2*(degree β p + 1/4))

variable {β p a n ρ T : ℝ}

theorem lift_bounds (hr : 1 ≤ ρ) (ht : 1 < T) (he : ρ^2 ≤ T) (β : ℝ) :
    β ≤ liftBy β ρ T ∧ liftBy β ρ T ≤ β+1/8 := by
  have hp := log_pos ht
  have hu := log_nonneg hr
  have hx := log_le_log (sq_pos_of_pos (zero_lt_one.trans_le hr)) he
  rw [log_pow] at hx
  norm_num at hx
  unfold liftBy
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    ((div_le_iff₀ (by positivity)).mpr (by linarith))⟩

theorem lift_power_eq (hr : 1 ≤ ρ) (ht : 1 < T) (β : ℝ) :
    T^(2*(liftBy β ρ T-β)) = √ρ := by
  have hx := log_pos ht
  have hp := zero_lt_one.trans ht
  have hf := zero_lt_one.trans_le hr
  rw [liftBy,add_sub_cancel_left,sqrt_eq_rpow,rpow_def_of_pos hp,rpow_def_of_pos hf]
  congr 1
  field_simp
  ring

theorem log_effective_eq_log (hn : 0 < n) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    log (effective a p n) * degree a p = log n := by
  have hd := zero_lt_one.trans_le (one_le_degree ha hp)
  change log (n^(1/degree a p))*degree a p = _
  rw [log_rpow hn]
  field_simp

theorem effective_div_effective_eq_effective_rpow (hn : 1 ≤ n) (hb : 0 < β) (hp : 0 ≤ p)
    (ha : β ≤ a) :
    (effective β p n / effective a p n)^(degree a p) =
      (effective β p n)^(2*(a-β)) := by
  have hi := zero_lt_one.trans_le hn
  have hx := zero_lt_one.trans_le (dimension_range_bounds hb.le hp hn).1
  have hy := zero_lt_one.trans_le (dimension_range_bounds (hb.trans_le ha).le hp hn).1
  rw [div_rpow hx.le hy.le,effective_rpow_eq (hb.trans_le ha).le hp hi,
    div_eq_iff hi.ne']
  have he := effective_rpow_eq hb.le hp hi
  calc
    _ = effective β p n^(2*(a-β)) * effective β p n^(degree β p) := by
      rw [← rpow_add hx];congr 1;unfold degree;ring
    _ = _ := by rw [he]

theorem gap_le (hn : 1 ≤ n) (hb : 0 < β) (hp : 0 ≤ p)
    (ha : β ≤ a) (ha' : a ≤ β+1/8) :
    effective β p n ≤ effective a p n * effective β p n^(2*(a-β)) ∧
    log (effective β p n) ≤ 2*log (effective a p n) := by
  have hi := zero_lt_one.trans_le hn
  have hl := (hb.trans_le ha).le
  have hq := one_le_degree hl hp
  have hu := (dimension_range_bounds hl hp hn).1
  have hx := zero_lt_one.trans_le hu
  have hd := dimension_anti hb.le hp hn ha
  constructor
  · rw [← effective_div_effective_eq_effective_rpow hn hb hp ha,← div_le_iff₀' hx]
    exact self_le_rpow_of_one_le ((one_le_div hx).mpr hd) hq
  have h₁ := log_effective_eq_log hi hb.le hp
  have h₂ := log_effective_eq_log hi hl hp
  have hh : degree a p ≤ 2*degree β p := by unfold degree;linarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (one_le_degree hb.le hp))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh (log_nonneg hu)]

end NonparametricBayes.AdaptiveCredibleBall
