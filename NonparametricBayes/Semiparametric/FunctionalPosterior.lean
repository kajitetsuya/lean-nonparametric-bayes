/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SeriesCentering

/-! # The scalar posterior and the sampling error of its mean
GV (2017), (12.24) and Theorem 12.17, pp. 385–386. The realization uses the canonical posterior kernel and the ordered-series representative.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

variable {c t : ℕ → ℝ} {v : ℕ → ℝ≥0} {σ : ℝ}

def estimate (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (y : ℕ → ℝ) :=
  linearSeries c (center v σ y)

/-- The conjugate posterior in the white noise model, with centered normal priors of variances `v
i`. -/
def canonical (v : ℕ → ℝ≥0) (σ : ℝ) :=
  sequencePosterior (fun _ => 0) v (fun _ => squared σ)

/-- The sampling kernel of the white noise sequence model with noise level `σ`. -/
def observation (σ : ℝ) := sequenceExperiment (fun _ : ℕ => squared σ)

theorem isMarkovKernel_canonical (v : ℕ → ℝ≥0) (σ : ℝ) : IsMarkovKernel (canonical v σ) := by
  unfold canonical;infer_instance

theorem isMarkovKernel_observation (σ : ℝ) : IsMarkovKernel (observation σ) := by
  unfold observation;infer_instance

attribute [instance] isMarkovKernel_canonical isMarkovKernel_observation

theorem canonical_posterior (v : ℕ → ℝ≥0) (hs : σ ≠ 0) :
    IsPosterior (sequenceLaw (fun _ => 0) v) (observation σ) (canonical v σ) :=
  sequencePosterior_isPosterior _ _ _ (fun _ => show squared σ ≠ 0 from
    (show 0 < squared σ from sq_pos_of_ne_zero hs).ne')

theorem sampling_functional (hv : ∀ i, 0 < v i) (hc : compatible c v) (hs : σ ≠ 0)
    (ht : definedAt c t)
    (hb : sumsTo (fun i => c i*drift (v i) (t i) σ) (bias c v σ t)) :
    (∀ᵐ y ∂observation σ t, definedAt c (center v σ y)) ∧
    MeasurePreserving (fun y => (estimate c v σ y-linearSeries c t)/σ) (observation σ t)
      (gaussianReal (bias c v σ t) (sampleVar c v σ)) :=
  centered_functional (X := center v σ) (by unfold center;fun_prop)
    (measurePreserving_samplingError hv t hs) hs (fun _ _ => rfl) (sample_summable hc hs) ht hb

theorem conditional_functional (hc : compatible c v) (hs : σ ≠ 0)
    {y : ℕ → ℝ} (hy : definedAt c (center v σ y)) :
    (∀ᵐ x ∂canonical v σ y, definedAt c x) ∧
    MeasurePreserving (fun x => (linearSeries c x-estimate c v σ y)/σ) (canonical v σ y)
      (gaussianReal 0 (postVar c v σ)) := by
  have hh : compatible c (fun i => squared (√(gain (v i) σ))) := by
    refine (post_summable hc hs).congr fun i => ?_
    change c i^2 * gain (v i) σ = c i^2 * √(gain (v i) σ)^2
    rw [sq_sqrt (gain_mem_Icc_zero _ _).1]
  exact centered_functional measurable_id (measurePreserving_posteriorError v hs y) hs
      (fun _ _ => rfl)
    hh hy (sumsTo_defined_zero _)

theorem map_linearSeries_eq_gaussianReal_estimate (hc : compatible c v) (hs : σ ≠ 0)
    {y : ℕ → ℝ} (hy : definedAt c (center v σ y)) :
    (canonical v σ y).map (linearSeries c) =
      gaussianReal (estimate c v σ y) (squared σ*postVar c v σ) := by
  have h := (conditional_functional hc hs hy).2
  have hx : HasLaw (fun x => (linearSeries c x-estimate c v σ y)/σ)
      (gaussianReal 0 (postVar c v σ)) (canonical v σ y) :=
    ⟨h.measurable.aemeasurable,h.map_eq⟩
  have he := (gaussianReal_const_add (gaussianReal_const_mul hx σ) (estimate c v σ y)).map_eq
  simp only [mul_zero,zero_add,mul_div_cancel₀ _ hs,add_sub_cancel] at he
  exact he

theorem integral_canonical_eq_estimate (hc : compatible c v) (hs : σ ≠ 0)
    {y : ℕ → ℝ} (hy : definedAt c (center v σ y)) :
    (∫ x, linearSeries c x ∂canonical v σ y) = estimate c v σ y := by
  have h := integral_id_gaussianReal (μ := estimate c v σ y) (v := squared σ*postVar c v σ)
  rw [← map_linearSeries_eq_gaussianReal_estimate hc hs hy,
      integral_map (measurable_linearSeries c).aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x) ((canonical v σ y).map (linearSeries c))
      from measurable_id.aestronglyMeasurable)] at h
  exact h

end NonparametricBayes.WhiteNoise
