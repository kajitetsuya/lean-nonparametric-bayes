/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalPosterior

/-! # Comparison at fixed and random truths
GV (2017), Theorem 12.17, p. 386. The total variation distance compares the law of the estimate under sampling to the centered conditional law. The latter is evaluated at a data point drawn at the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

variable {c t : ℕ → ℝ} {v : ℕ → ℝ≥0} {σ : ℝ}

/-- The functional with coefficients `c` is defined at the truth `t`, and the series of its bias
converges. -/
def admissible (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (t : ℕ → ℝ) :=
  definedAt c t ∧ sumsTo (fun i => c i*drift (v i) (t i) σ) (bias c v σ t)

theorem admissible_prior (hc : compatible c v) (hs : σ ≠ 0) :
    ∀ᵐ t ∂sequenceLaw (fun _ => 0) v, admissible c v σ t :=
  (functional_law hc (sumsTo_defined_zero _)).1.and
      (ae_sumsTo_drift_and_measurePreserving_bias hc hs).1

theorem admissible_rows (hc : compatible c v) (s : ℕ → ℝ) :
    ∀ᵐ t ∂sequenceLaw (fun _ => 0) v, ∀ n, s n ≠ 0 → admissible c v (s n) t := by
  refine ae_all_iff.mpr fun n => ?_
  by_cases h : s n = 0
  · simp [h]
  exact (admissible_prior hc h).mono fun _ ht _ => ht

def posteriorMean (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (y : ℕ → ℝ) :=
  ∫ x, linearSeries c x ∂canonical v σ y

theorem ae_tvDist_map_posteriorMean_eq_gap (hv : ∀ i, 0 < v i) (hc : compatible c v) (hs : σ ≠ 0)
    (ht : admissible c v σ t) :
    ∀ᵐ y ∂observation σ t,
      tvDist ((observation σ t).map (fun z => (posteriorMean c v σ z-linearSeries c t)/σ))
        ((canonical v σ y).map (fun x => (linearSeries c x-posteriorMean c v σ y)/σ)) =
      gap c v σ t := by
  obtain ⟨hd,hl⟩ := sampling_functional hv hc hs ht.1 ht.2
  have he : posteriorMean c v σ =ᵐ[observation σ t] estimate c v σ :=
    hd.mono fun _ h => integral_canonical_eq_estimate hc hs h
  have hx : (fun z => (posteriorMean c v σ z-linearSeries c t)/σ) =ᵐ[observation σ t]
      fun z => (estimate c v σ z-linearSeries c t)/σ := he.mono fun _ h => congrArg (fun z => (z-linearSeries c t)/σ) h
  filter_upwards [hd,he] with y hy hm
  rw [Measure.map_congr hx,hl.map_eq,hm,(conditional_functional hc hs hy).2.map_eq]
  rfl

end NonparametricBayes.WhiteNoise
