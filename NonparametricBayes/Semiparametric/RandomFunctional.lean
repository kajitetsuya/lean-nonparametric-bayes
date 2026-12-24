/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PriorVariation

/-! # Square-summable functionals at a random truth
GV (2017), Theorem 12.17(iii), printed as the second (ii) on p. 386. The probability here is over the prior draw, with no averaging over observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {c : ℕ → ℝ} {v : ℕ → ℝ≥0} {s : ℕ → ℝ}

theorem displacement_limit (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hu : compatible c v) (hs : Tendsto s atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, s n ≠ 0) :
    Tendsto (fun n => (spread (displacement c v (s n)) v:ℝ)) atTop (𝓝 0) := by
  have hh := (post_limit hv hc hs).sub (sample_limit hv hc hs)
  rw [sub_self] at hh
  exact hh.congr' (hn.mono fun n h => (spread_displacement hu h).symm)

theorem square_prior_limit (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hu : compatible c v) (hs : Tendsto s atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, s n ≠ 0) :
    TendstoInMeasure (sequenceLaw (fun _ => 0) v) (fun n => gap c v (s n)) atTop (fun _ => 0) := by
  by_cases h : c = 0
  · apply tendstoInMeasure_iff_norm.mpr
    intro ε hε
    simp [h,gap_zero,not_le.mpr hε]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp : 0 < ∑' i, c i^2 := hc.tsum_pos (fun _ => sq_nonneg _) i (sq_pos_of_ne_zero hi)
  exact gaussian_prior_comparison (m := fun n => bias c v (s n)) hp
    (sample_limit hv hc hs) (post_limit hv hc hs) (displacement_limit hv hc hu hs hn)
    (hn.mono fun _ h => (bias_law hu h).2)

theorem noise_ne {n : ℕ} (hn : 0 < n) : noise n ≠ 0 := by
  unfold noise
  positivity

theorem functional_gap_tendstoInMeasure (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hu : compatible c v) :
    (∀ᵐ t ∂sequenceLaw (fun _ => 0) v, ∀ n, 0 < n → admissible c v (noise n) t) ∧
    TendstoInMeasure (sequenceLaw (fun _ => 0) v) (fun n => gap c v (noise n)) atTop
      (fun _ => 0) :=
  ⟨(admissible_rows hu noise).mono fun _ h n hn => h n (noise_ne hn),
    square_prior_limit hv hc hu noise_limit ((eventually_gt_atTop 0).mono fun _ h => noise_ne h)⟩

end NonparametricBayes.WhiteNoise
