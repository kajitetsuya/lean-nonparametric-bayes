/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MildOperator
public import NonparametricBayes.Coverage.ScoreEnvelope

/-! # Head and tail bounds for inverse shrinkage
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26. The inequalities are uniform over the nonnegative smoothness parameter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k : Seq} {n a p B : ℝ}

theorem mild.odds_bounds (h : mild k p B) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    n/(freq i)^degree a p/B ≤ odds k n a i ∧
    odds k n a i ≤ B*(n/(freq i)^degree a p) := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hb := h.pos
  have he : n/(freq i)^degree a p = n*(freq i)^(-2*p)/(freq i)^(1+2*a) := by
    rw [neg_mul,rpow_neg hx.le,← div_eq_mul_inv,div_div,
      ← rpow_add hx,show 2*p+(1+2*a) = degree a p by unfold degree;ring]
  rw [he,odds_eq]
  obtain ⟨hl,hu⟩ := h.2.2 i
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hn.le) (by positivity))
    exact le_of_eq (by ring)
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hn.le)
    (by positivity)) ?_
  exact le_of_eq (by ring)

theorem mild.one_le_multiplier (h : mild k p B) (hn : 0 < n) (ha : 0 ≤ a) {i : ℕ}
    (hi : freq i ≤ effective a p n) :
    1/(1+B) ≤ multiplier k n a i := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hb := h.pos
  have he := (rpow_le_rpow hx.le hi (zero_le_one.trans (one_le_degree ha h.1))).trans_eq
    (effective_rpow_eq ha h.1 hn)
  have hl : 1/B ≤ odds k n a i :=
    (div_le_div_of_nonneg_right ((one_le_div (by positivity)).mpr he) hb.le).trans
      (h.odds_bounds hn a i).1
  have hu := odds_pos h.ne_zero hn a i
  rw [← shrink_eq h.ne_zero hn,shrink,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(div_le_iff₀ hb).mp hl]

theorem mild.multiplier_le_effective (h : mild k p B) (hn : 0 < n) (ha : 0 ≤ a) {i : ℕ}
    (hi : effective a p n ≤ freq i) :
    multiplier k n a i ≤ B*(effective a p n/freq i) := by
  have he : 0 < effective a p n := by unfold effective;positivity
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hl := rpow_le_self_of_le_one (div_nonneg he.le hx.le)
    ((div_le_one hx).mpr hi) (one_le_degree ha h.1)
  rw [div_rpow he.le hx.le,effective_rpow_eq ha h.1 hn] at hl
  rw [← shrink_eq h.ne_zero hn]
  exact (shrink_range (odds_pos h.ne_zero hn a i).le).2.2.trans
    ((h.odds_bounds hn a i).2.trans (mul_le_mul_of_nonneg_left hl h.pos.le))

theorem mild.multiplier_mem_Ioc_zero (h : mild k p B) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    multiplier k n a i ∈ Ioc (0:ℝ) 1 := by
  rw [multiplier_eq h.ne_zero hn]
  have he := precision_pos h.ne_zero a i
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right he.le)⟩

end NonparametricBayes.AdaptiveCredibleBall
