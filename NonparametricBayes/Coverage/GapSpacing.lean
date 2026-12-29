/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapSequence

/-! # Spacing at the prescribed sample sizes
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. Real precisions at least one are allowed. The gap construction yields a single truth for the full sequence of inflation factors.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open scoped Topology
variable {β p : ℝ} {ρ T n : Seq}

/-- The precisions and the gap ratios are at least one, the ratios are monotone, and the
precisions grow fast enough to separate consecutive gaps. -/
def spacing (n ρ : Seq) (β p : ℝ) :=
  (∀ j, 1 ≤ n j) ∧ (∀ j, 1 ≤ ρ j) ∧ Monotone ρ ∧
    ∀ j, (2*ρ (j+1)^2)^degree β p * n j ≤ n (j+1)

theorem spacing.separated_effective (h : spacing n ρ β p) (hb : 0 < β) (hp : 0 ≤ p) :
    separated ρ (fun j => effective β p (n j)) := by
  obtain ⟨hn,hr,hm,he⟩ := h
  have ht := zero_lt_one.trans_le (one_le_degree hb.le hp)
  refine ⟨hr,hm,fun j => (dimension_range_bounds hb.le hp (hn j)).1,fun j => ?_⟩
  have hx := zero_lt_one.trans_le (hr (j+1))
  have hy := zero_lt_one.trans_le (hn j)
  have hh := rpow_le_rpow (show 0 ≤ (2*ρ (j+1)^2)^degree β p * n j by positivity)
    (he j) (show 0 ≤ 1/degree β p by positivity)
  rw [mul_rpow (by positivity) hy.le,← rpow_mul (by positivity),
    mul_one_div_cancel ht.ne',rpow_one] at hh
  exact hh

theorem separated.ge_index (h : separated ρ T) (j : ℕ) : (j:ℝ)+1 ≤ T j := by
  induction j with
  | zero => simpa using h.2.2.1 0
  | succ j ih =>
    have he := (le_div_iff₀ (zero_lt_one.trans_le (h.1 (j+1)))).mp (h.next j).1
    have hx := mul_le_mul_of_nonneg_left (h.1 (j+1)) (show 0 ≤ 2*T j by linarith [h.2.2.1 j])
    push_cast
    linarith [h.2.2.1 j]

theorem separated.tendsto_atTop (h : separated ρ T) : Tendsto T atTop atTop :=
  tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans (h.ge_index j))
    tendsto_natCast_atTop_atTop

theorem separated.eventually_square_le (h : separated ρ T) : ∀ᶠ j in atTop, (ρ j)^2 ≤ T j := by
  filter_upwards [eventually_gt_atTop 0] with j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have he := mul_le_mul_of_nonneg_right (h.2.2.1 i) (sq_nonneg (ρ (i+1)))
  refine le_trans ?_ (h.2.2.2 i)
  nlinarith [sq_nonneg (ρ (i+1))]

theorem spacing.tendsto_atTop (h : spacing n ρ β p) (hb : 0 < β) (hp : 0 ≤ p) :
    Tendsto n atTop atTop :=
  tendsto_atTop_mono (fun j => (dimension_range_bounds hb.le hp (h.1 j)).2)
    (h.separated_effective hb hp).tendsto_atTop

end NonparametricBayes.AdaptiveCredibleBall
