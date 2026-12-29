/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SlowInflation

/-! # A discontinuous cap and an inflation constraint
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Along twice the odd integers the cap reaches its upper envelope, while at the preceding half-index it vanishes. Slow variation then forces bounded inflation on this subsequence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology

def oddRow (j : ℕ) := 2*j+1
def highRow (j : ℕ) := 2*oddRow j
/-- A discontinuous search cap that equals `smoothCap C n` when `n` is `2` modulo `4` and vanishes
otherwise. -/
def oscillating (C : ℝ) (n : ℕ) := if n%4 = 2 then smoothCap C n else 0

theorem highRow_eq (C : ℝ) (j : ℕ) :
    oscillating C (highRow j) = smoothCap C (highRow j) ∧
    oscillating C (oddRow j) = 0 := by
  unfold oscillating highRow oddRow
  exact ⟨ite_eq_left (by omega),ite_eq_right (by omega)⟩

theorem tendsto_oddRow : Tendsto oddRow atTop atTop :=
  tendsto_atTop_mono (f := id) (fun j => show j ≤ 2*j+1 by omega) tendsto_id

theorem tendsto_highRow : Tendsto highRow atTop atTop :=
  tendsto_atTop_mono (f := oddRow) (fun j => show oddRow j ≤ 2*oddRow j by omega) tendsto_oddRow

theorem oscillating_allowed {C : ℝ} (hc : 0 < C) :
    allowed atTop Nat.cast (oscillating C) C := by
  refine .of_forall fun j => ?_
  unfold oscillating smoothCap
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨le_rfl,by positivity⟩

theorem tendsto_oscillating {C : ℝ} (hc : 0 < C) :
    Tendsto (fun j => oscillating C (highRow j)) atTop atTop := by
  simp_rw [fun j => (highRow_eq C j).1,smoothCap]
  exact (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_highRow))).const_mul_atTop hc

theorem eventually_high_inflation_le {U : ℕ → ℝ} {C R D : ℝ}
    (hU : ∀ᶠ n in atTop, 0 < U n)
    (hslow : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => U ⌊t*n⌋₊/U n) atTop (𝓝 1))
    (horder : ∀ᶠ n in atTop, U n ≤ D*R^(oscillating C n)) :
    ∀ᶠ j in atTop, U (highRow j) ≤ 2*D := by
  have he := (hslow (1/2) (by norm_num)).comp tendsto_highRow
  filter_upwards [tendsto_highRow.eventually hU,tendsto_oddRow.eventually horder,
    he.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with j hj hu ht
  have h : ⌊(1/2:ℝ)*highRow j⌋₊ = oddRow j := by
    rw [show (1/2:ℝ)*highRow j = (oddRow j:ℝ) by unfold highRow;push_cast;ring,
      Nat.floor_natCast]
  change 1/2 < U ⌊(1/2:ℝ)*highRow j⌋₊/U (highRow j) at ht
  rw [h,lt_div_iff₀ hj] at ht
  rw [(highRow_eq C j).2,rpow_zero,mul_one] at hu
  linarith

end NonparametricBayes.AdaptiveCredibleBall
