/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikeTail

/-! # Lower energy of the polished block before the spike
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Definition 3.2, PDF pp. 8–9. Before the block reaches the last spike, at least half its starting frequency worth of coordinates carry the reciprocal-square head.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (freq freq_ge)
open Finset
variable {d W : ℝ} {m : ℕ}

theorem window_eq_Ico (m : ℕ) : window 2 m = Finset.Ico (m-1) (2*m) := by
  have he : (2:ℝ)*m = (↑(2*m:ℕ):ℝ) := by push_cast;rfl
  rw [window,he,Nat.floor_natCast]

theorem le_sum_window (hd : 12 ≤ d) (hw : 0 < W) (hm : 2 ≤ m)
    (hs : 2*m ≤ lastSite d) :
    W*d/(8*m) ≤ ∑ i ∈ window 2 m, spikeTruth d W i^2 := by
  have hp : 0 < d := by linarith
  have h₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hu : 2*(m:ℝ) ≤ 4*d/3 := by
    have hx := (site_bounds hd).2
    unfold freq at hx
    linarith [show 2*(m:ℝ) ≤ lastSite d by exact_mod_cast hs]
  let S := Finset.Ico (m-1) (m-1+(m+1)/2)
  have hl (i : ℕ) (hi : i ∈ S) : W*d/(2*(m:ℝ))^2 ≤ spikeTruth d W i^2 := by
    obtain ⟨hx,hy⟩ := mem_Ico.mp hi
    have he : 2*freq i ≤ 3*m := by
      unfold freq
      exact_mod_cast (show 2*(i+1) ≤ 3*m by omega)
    have h₁ : i ≠ 0 := by omega
    have h₂ : freq i ≤ d := by linarith
    rw [sq_spikeTruth_eq_spikeHead hd hw,spikeHead,ite_eq_left ⟨h₁,h₂⟩]
    have hf := zero_lt_one.trans_le (freq_ge i)
    refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hf.le (by linarith) 2)
  have hh := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have hS : (m:ℝ) ≤ 2*S.card := by
    unfold S
    rw [Nat.card_Ico]
    exact_mod_cast (show m ≤ 2*(m-1+(m+1)/2-(m-1)) by omega)
  have hsub : S ⊆ window 2 m := by
    rw [window_eq_Ico]
    intro i hi
    obtain ⟨hx,hy⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hx,by omega⟩
  refine le_trans ?_ (hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => sq_nonneg _)))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hS (show 0 ≤ W*d*m by positivity)]

end NonparametricBayes.AdaptiveCredibleBall
