/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchPosterior

/-! # An explicit polynomial search at the printed leakage threshold
Rousseau and Szabó, arXiv:1609.05067v4, A2(i) and Theorem 2, PDF pp. 8 and 14. The last half of the search provides n^6 possible signals. A leakage of n^(-5) beats each competing likelihood by a factor of n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {m : ℕ}

/-- The labels searched in row `m`, from `m ^ 6` up to but not including `2 * m ^ 6`. -/
def tokens (m : ℕ) := Finset.Ico (m^6) (2*m^6)
def candidates (m : ℕ) := Finset.range (2*m^6)
/-- The width `m ^ (-5)` of the revealing part of each segment. -/
def leak (m : ℕ) := ((m:ℝ)^5)⁻¹

theorem tokens_card (m : ℕ) : (tokens m).card = m^6 := by
  rw [tokens,Nat.card_Ico]
  omega

theorem tokens_nonempty (hm : 0 < m) : (tokens m).Nonempty := by
  rw [← Finset.card_pos,tokens_card]
  positivity

theorem zero_notMem_tokens (hm : 0 < m) : 0 ∉ tokens m := by
  have hh : 0 < m^6 := by positivity
  exact fun h => hh.not_ge (Finset.mem_Ico.mp h).1

theorem tokens_subset (m : ℕ) : tokens m ⊆ candidates m :=
  fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2

theorem card_candidates_le_pow (hm : 2 ≤ m) : (candidates m).card ≤ m^7 := by
  rw [candidates,Finset.card_range,show m^7 = m*m^6 by ring]
  exact Nat.mul_le_mul_right _ hm

theorem leak_mem_Ioc_zero (hm : 0 < m) : leak m ∈ Ioc (0:ℝ) 1 := by
  have ht : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact ⟨by unfold leak;positivity,inv_le_one_of_one_le₀ (one_le_pow₀ ht)⟩

theorem leak_eq_exp (hm : 0 < m) : leak m = exp (-(5*log m)) := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [exp_neg,show (5:ℝ) = ↑(5:ℕ) by norm_num,exp_natCast_mul,exp_log hp]
  rfl

theorem inv_card_tokens_lt_ofReal_leak (hm : 1 < m) :
    ((tokens m).card:ℝ≥0∞)⁻¹ < ENNReal.ofReal (leak m) := by
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  rw [tokens_card,← ENNReal.ofReal_natCast,Nat.cast_pow,← ENNReal.ofReal_inv_of_pos (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (leak_mem_Ioc_zero (by omega : 0 < m)).1).mpr
  unfold leak
  rw [← one_div,← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hp (by decide : 5 < 6))

theorem inv_card_tokens_eq_ofReal_inv (hm : 0 < m) :
    ((tokens m).card:ℝ≥0∞)⁻¹ / ENNReal.ofReal (leak m) = ENNReal.ofReal ((m:ℝ)⁻¹) := by
  rw [tokens_card,← ENNReal.ofReal_natCast,Nat.cast_pow,← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos (leak_mem_Ioc_zero hm).1]
  congr 1
  unfold leak
  field_simp

end NonparametricBayes.SieveCoverage
