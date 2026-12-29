/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavySobolevPriors

/-! # Dyadic counting with a real frequency cutoff
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3 and (16), PDF pp. 9–10. Every level has its own
finite location type. The next dyadic frequency is strictly larger
than the statistical threshold and at most twice as large.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

/-- A wavelet index: a level `l` and one of `2 ^ l` locations. -/
abbrev Wave := Σ l : ℕ, Fin (2^l)

def dyad (l : ℕ) := (2:ℝ)^l

/-- The frequency `2 ^ l` of a wavelet at level `l`. -/
def waveFreq (i : Wave) := dyad i.1

def firstAbove (x : ℝ) :=
  Nat.find (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2))

theorem dyad_ge (l : ℕ) : 1 ≤ dyad l := one_le_pow₀ (by norm_num)
theorem wave_ge (i : Wave) : 1 ≤ waveFreq i := dyad_ge _

theorem dyad_mono : Monotone dyad := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem lt_dyad (x : ℝ) : x < dyad (firstAbove x) :=
  Nat.find_spec (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2))

theorem dyad_le {x : ℝ} {l : ℕ} (hl : l < firstAbove x) : dyad l ≤ x :=
  le_of_not_gt (Nat.find_min (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)) hl)

theorem dyad_le_two_mul {x : ℝ} (hx : 1 ≤ x) : dyad (firstAbove x) ≤ 2*x := by
  cases hj : firstAbove x with
  | zero => simp only [dyad,pow_zero];linarith
  | succ j =>
    have he := dyad_le (by omega : j < firstAbove x)
    unfold dyad at *
    rw [pow_succ]
    linarith

def heads (j : ℕ) : Finset Wave :=
  (Finset.range j).sigma fun _ => Finset.univ

theorem mem_heads_iff_fst_lt (j : ℕ) (i : Wave) : i ∈ heads j ↔ i.1 < j := by
  simp [heads]

theorem heads_card (j : ℕ) : (heads j).card+1 = 2^j := by
  rw [heads,Finset.card_sigma]
  simp only [Finset.card_univ,Fintype.card_fin]
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,pow_succ];omega

theorem card_heads_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    ((heads (firstAbove x)).card:ℝ) ≤ 2*x := by
  refine le_trans ?_ (dyad_le_two_mul hx)
  unfold dyad
  exact_mod_cast show (heads (firstAbove x)).card ≤ 2^firstAbove x by
    have := heads_card (firstAbove x)
    omega

theorem tsum_eq (U : ℕ → ℝ≥0∞) (j : ℕ) (h : ∀ l < j, U l = 0) :
    (∑' l, U l) = ∑' r, U (r+j) := by
  have hi : Function.Injective (fun r : ℕ => r+j) := fun _ _ e => Nat.add_right_cancel e
  refine (hi.tsum_eq (f := U) ?_).symm
  intro l hl
  have he : j ≤ l := le_of_not_gt fun he => hl (h l he)
  exact ⟨l-j,Nat.sub_add_cancel he⟩

theorem wave_blocks_eq (v : Wave → ℝ≥0∞) :
    (∑' i, v i) = ∑' l : ℕ, ∑ k : Fin (2^l), v ⟨l,k⟩ := by
  refine (tsum_sigma' v).trans (tsum_congr fun l => ?_)
  exact tsum_fintype _

theorem wave_count_eq {v : Wave → ℝ≥0∞} (j : ℕ) (h : ∀ i ∈ heads j, v i = 0) :
    (∑' i, v i) = ∑' r : ℕ, ∑ k : Fin (2^(r+j)), v ⟨r+j,k⟩ := by
  refine (wave_blocks_eq v).trans (tsum_eq (fun l => ∑ k : Fin (2^l), v ⟨l,k⟩) j ?_)
  intro l hl
  exact Finset.sum_eq_zero fun k _ => h ⟨l,k⟩ ((mem_heads_iff_fst_lt j _).mpr hl)

theorem dyad_mul (j r : ℕ) : dyad (r+j) = dyad r*dyad j := pow_add _ _ _

end NonparametricBayes.HeavyTailedSeries
