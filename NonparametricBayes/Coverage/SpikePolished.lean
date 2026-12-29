/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikeBlock

/-! # A uniform polished class for the irregular search example
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The polished constants are ρ=2, L₀=32, and N₀=2, independently of the amplitude and the effective dimension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (freq)
open Finset
variable {d W : ℝ}

theorem spike_polished (hd : 12 ≤ d) (hw : 0 < W) :
    polished (spikeTruth d W) 2 32 2 := by
  have hl := (site_bounds hd).1
  have hu := (site_bounds hd).2
  unfold freq at hl hu
  have hj : 0 < lastSite d := by
    by_contra! h
    have he : lastSite d = 0 := by omega
    rw [he,Nat.cast_zero] at hl
    linarith
  refine ⟨by simp [spikeTruth,spikeHead,Ne.symm hj.ne'],summable_sq_spikeTruth hd W,?_⟩
  intro m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_cases h₀ : lastSite d < m-1
  · have hs (i : ℕ) : spikeTruth d W (m-1+i)^2 = 0 := by
      rw [spikeTruth_eq_zero hd W (by omega)]
      norm_num
    simp_rw [hs,tsum_zero]
    positivity
  refine (tsum_sq_spikeTruth_le hd hw hm).trans ?_
  by_cases hs : 2*m ≤ lastSite d
  · have he : (m:ℝ) ≤ d := by
      linarith [show 2*(m:ℝ) ≤ lastSite d by exact_mod_cast hs]
    have hh := le_sum_window hd hw hm hs
    rw [div_le_iff₀ (by positivity)] at hh
    rw [← le_sub_iff_add_le,div_le_iff₀ hm']
    linarith only [hh,mul_le_mul_of_nonneg_left he hw.le,mul_pos hw (show 0 < d by linarith)]
  have he : d ≤ 2*(m:ℝ) := by
    linarith [show (lastSite d:ℝ)+1 ≤ 2*m by exact_mod_cast (show lastSite d+1 ≤ 2*m by omega)]
  have hi : lastSite d ∈ window 2 m := by
    rw [window_eq_Ico,Finset.mem_Ico]
    omega
  have hu' := Finset.single_le_sum (f := fun i => spikeTruth d W i^2)
    (fun i _ => sq_nonneg _) hi
  rw [sq_spikeTruth_eq hd hw] at hu'
  have ht : 2*W*d/m ≤ 4*W := by
    rw [div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_left he hw.le]
  linarith

end NonparametricBayes.AdaptiveCredibleBall
