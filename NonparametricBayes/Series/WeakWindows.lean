/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LogCutoffRate

/-! # One family of windows for two high frequency regimes
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. The cap includes a flat allowance
on the first n entries and a summable power tail. It pays for a
truncated multiplier as large as n⁻², including a square-root
interpretation of the variance parameter in (7).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def slack (β : ℝ) := 1/(6*(2*β+1))

def flatWidth (β : ℝ) (n : ℕ) := (n:ℝ)^(-1+3*slack β)

def tolerance (β : ℝ) (n i : ℕ) :=
  max (if i < n then flatWidth β n else 0) (powerScale β (freq i))

def sobWindow (β d : ℝ) (n : ℕ) := ⌈logDimension β d n⌉₊

variable {β d : ℝ} {n : ℕ}

theorem slack_pos (hb : 0 < β) : 0 < slack β := by unfold slack;positivity

theorem slack_le (hb : 0 < β) : 3*slack β ≤ 1 := by
  rw [slack,← mul_div_assoc,div_le_one (by positivity)]
  linarith

theorem sq_flatWidth_le_sharpRate (hb : 0 < β) (hn : 0 < n) (hl : 1 ≤ log n) (hd : 0 < d) :
    n * (flatWidth β n)^2 ≤ sharpRate β d n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh : 0 < 2*β+1 := by positivity
  have he : 1+(-1+3*slack β)*((2:ℕ):ℝ) = -(2*β/(2*β+1)) := by
    unfold slack
    push_cast
    field_simp
    ring
  rw [flatWidth,← rpow_mul_natCast hp.le]
  conv_lhs => lhs; rw [← rpow_one (n:ℝ)]
  rw [← rpow_add hp,he,rpow_neg hp.le,sharpRate,div_rpow (zero_le_one.trans (one_le_rpow hl hd.le)) hp.le,
    div_eq_mul_inv]
  exact le_mul_of_one_le_left (by positivity) (one_le_rpow (one_le_rpow hl hd.le) (by positivity))

theorem tolerance_pos (β : ℝ) (n i : ℕ) : 0 < tolerance β n i := by
  have hi := zero_lt_one.trans_le (freq_ge i)
  exact lt_of_lt_of_le (by unfold powerScale;positivity : 0 < powerScale β (freq i))
    (le_max_right _ _)

theorem tolerance_le (hb : 0 < β) (hn : 0 < n) (i) : tolerance β n i ≤ 1 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  refine max_le ?_ (rpow_le_one_of_one_le_of_nonpos (freq_ge i) (by linarith))
  split
  · exact rpow_le_one_of_one_le_of_nonpos h (by linarith [slack_le hb])
  exact zero_le_one

theorem sobWindow_bounds (hb : 0 < β) (hd : 0 < d) :
    ∀ᶠ n in atTop, 0 < sobWindow β d n ∧ sobWindow β d n ≤ n ∧
      logDimension β d n ≤ sobWindow β d n ∧
      (sobWindow β d n:ℝ) ≤ 2*logDimension β d n := by
  filter_upwards [logDimension_bounds hb hd] with n h
  have hp := zero_lt_one.trans_le h.1
  exact ⟨Nat.ceil_pos.mpr hp,Nat.ceil_le.mpr h.2.1,Nat.le_ceil _,
    (Nat.ceil_lt_add_one hp.le).le.trans (by linarith [h.1])⟩

theorem ofReal_sq_tolerance_le (β : ℝ) (n i : ℕ) :
    ENNReal.ofReal ((tolerance β n i)^2) ≤
      (if i < n then ENNReal.ofReal ((flatWidth β n)^2) else 0) +
      ENNReal.ofReal ((freq i)^(-(2*β)-1)) := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have he : (powerScale β (freq i))^2 = (freq i)^(-(2*β)-1) := by
    rw [powerScale,← rpow_mul_natCast hx.le];congr 1;push_cast;ring
  unfold tolerance
  rcases max_choice (if i < n then flatWidth β n else 0) (powerScale β (freq i)) with h|h
  · rw [h]
    split <;> simp
  rw [h,he]
  exact le_add_self

end NonparametricBayes.HeavyTailedSeries
