/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.DimensionPenalty
public import NonparametricBayes.Coverage.TraceSplit

/-! # A polished sequence with a single outlying frequency
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The head has energy proportional to the reciprocal squared frequency, and a final spike lies beyond the effective dimension. The first coordinate vanishes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (freq freq_ge)
open Finset

def lastSite (d : ℝ) := ⌈5*d/4⌉₊-1

def spikeHead (d W : ℝ) (i : ℕ) :=
  if i ≠ 0 ∧ freq i ≤ d then W*d/(freq i)^2 else 0

def spikeTruth (d W : ℝ) (i : ℕ) :=
  √(spikeHead d W i + if i = lastSite d then W else 0)

variable {d W : ℝ}

theorem site_bounds (hd : 12 ≤ d) :
    5*d/4 ≤ freq (lastSite d) ∧ freq (lastSite d) ≤ 4*d/3 := by
  have hu : 0 < ⌈5*d/4⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have he : freq (lastSite d) = (⌈5*d/4⌉₊:ℝ) := by
    unfold freq lastSite
    exact_mod_cast (show ⌈5*d/4⌉₊-1+1=⌈5*d/4⌉₊ by omega)
  rw [he]
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*d/4)]⟩

theorem head_nonneg (hd : 12 ≤ d) (hw : 0 < W) (i : ℕ) : 0 ≤ spikeHead d W i := by
  have hp : 0 < d := by linarith
  unfold spikeHead
  split <;> positivity

theorem sq_spikeTruth_eq_spikeHead (hd : 12 ≤ d) (hw : 0 < W) (i : ℕ) :
    spikeTruth d W i ^ 2 = spikeHead d W i + if i = lastSite d then W else 0 := by
  rw [spikeTruth,sq_sqrt (add_nonneg (head_nonneg hd hw i) (by split <;> positivity))]

theorem sq_spikeTruth_eq (hd : 12 ≤ d) (hw : 0 < W) :
    spikeTruth d W (lastSite d)^2 = W := by
  have he : ¬ freq (lastSite d) ≤ d := by linarith [(site_bounds hd).1]
  simp [sq_spikeTruth_eq_spikeHead hd hw,spikeHead,he]

theorem spikeTruth_eq_zero (hd : 12 ≤ d) (W : ℝ) {i : ℕ} (hi : lastSite d < i) :
    spikeTruth d W i = 0 := by
  have he : ¬freq i ≤ d := by
    have hx := (site_bounds hd).1
    unfold freq at *
    linarith [show (lastSite d:ℝ) < i by exact_mod_cast hi]
  simp [spikeTruth,spikeHead,he,hi.ne']

theorem summable_sq_spikeTruth (hd : 12 ≤ d) (W : ℝ) :
    Summable fun i => spikeTruth d W i ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (lastSite d+1)) fun i hi => by
    rw [spikeTruth_eq_zero hd W (by simp only [Finset.mem_range] at hi;omega)]
    norm_num

end NonparametricBayes.AdaptiveCredibleBall
