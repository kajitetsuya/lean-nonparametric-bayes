/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BiasObstruction
public import NonparametricBayes.Coverage.LiftedRate

/-! # Bias on the surviving block of a gapped truth
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. Every integer frequency in [T,2T) contributes once the regularity reaches β. Signs of the coefficients are irrelevant.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

def core (t : Seq) (M β T : ℝ) :=
  ∀ i, T ≤ freq i → freq i < 2*T → t i^2 = M*(prior β i:ℝ)

def corePrice (B β : ℝ) := (1/(1+B))^2 * 2^(-(1+2*β)) / 4

theorem corePrice_pos {B : ℝ} (hB : 0 < B) (β : ℝ) : 0 < corePrice B β := by
  unfold corePrice;positivity

variable {k t : Seq} {p B n β a M T : ℝ}

theorem le_residual (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ha : β ≤ a) {i : ℕ} (hi : effective β p n ≤ freq i) :
    1/(1+B) ≤ 1-multiplier k n a i := by
  have hp := zero_lt_one.trans_le hn
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hh := (effective_rpow_eq hb.le h.1 hp).symm.trans_le
    (rpow_le_rpow (zero_le_one.trans (dimension_range_bounds hb.le h.1 hn).1) hi
      (zero_le_one.trans (one_le_degree hb.le h.1)))
  have hu := (h.odds_bounds hp β i).2.trans (mul_le_of_le_one_right h.pos.le
    ((div_le_one (by positivity)).mpr hh))
  have hl := odds_pos h.ne_zero hp β i
  refine le_trans ?_ (sub_le_sub_left (multiplier_anti h hp i ha) _)
  change 1/(1+B) ≤ 1-multiplier k n β i
  rw [← shrink_eq h.ne_zero hp,shrink,show 1-odds k n β i/(1+odds k n β i) =
    1/(1+odds k n β i) by field_simp;ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem le_freq_and_freq_lt_two_mul (hT : 4 ≤ T) {i : ℕ}
    (hi : i ∈ Finset.Ico ⌈T⌉₊ (⌈T⌉₊+halfBlock T)) :
    T ≤ freq i ∧ freq i < 2*T := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  have he : T ≤ (i:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
  have hv : (i:ℝ)+1 ≤ (⌈T⌉₊:ℝ)+halfBlock T := by exact_mod_cast hu
  unfold freq
  constructor <;> linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T),(half_size_bounds hT).2]

theorem sq_le_sq_bias (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β) (ha : β ≤ a)
    (hm : 0 < M) (ht : core t M β (effective β p n)) {i : ℕ}
    (hi : effective β p n ≤ freq i ∧ freq i < 2*effective β p n) :
    (1/(1+B))^2*(M*(2*effective β p n)^(-(1+2*β))) ≤ bias k t n a i^2 := by
  have he := zero_lt_one.trans_le (dimension_range_bounds hb.le h.1 hn).1
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hu := h.pos
  rw [bias,mul_pow,neg_sq,ht i hi.1 hi.2,prior_coe]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_residual h hn hb ha hi.1) 2)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hi.2.le (by linarith)) hm.le)
    (by positivity) (sq_nonneg _)

end NonparametricBayes.AdaptiveCredibleBall
