/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.AffineLimit

/-! # Exact sampling and conditional laws of scaled fluctuations
GV (2017), (12.21)–(12.23), pp. 383–384. These are pushforwards of the sampling kernel and the specified posterior. No domination between the sampling and predictive laws is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

variable {J : Type*}

def center (v : J → ℝ≥0) (σ : ℝ) (y : J → ℝ) (i : J) := gain (v i) σ*y i

def samplingError (v : J → ℝ≥0) (t : J → ℝ) (σ : ℝ) (y : J → ℝ) (i : J) :=
  (center v σ y i - t i)/σ

def posteriorError (v : J → ℝ≥0) (σ : ℝ) (y x : J → ℝ) (i : J) :=
  (x i - center v σ y i)/σ

/-- The sampling law of the scaled error of the posterior mean at the truth `t`. -/
def sampling (v : J → ℝ≥0) (t : J → ℝ) (σ : ℝ) :=
  sequenceLaw (fun i => drift (v i) (t i) σ) (fun i => squared (gain (v i) σ))

/-- The conditional law of the scaled fluctuation of the parameter around the posterior mean. -/
def conditional (v : J → ℝ≥0) (σ : ℝ) :=
  sequenceLaw (fun _ => 0) (fun i => squared (√(gain (v i) σ)))

theorem isProbabilityMeasure_sampling (v : J → ℝ≥0) (t : J → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (sampling v t σ) := by unfold sampling;infer_instance

theorem isProbabilityMeasure_conditional (v : J → ℝ≥0) (σ : ℝ) :
    IsProbabilityMeasure (conditional v σ) := by unfold conditional;infer_instance

attribute [instance] isProbabilityMeasure_sampling isProbabilityMeasure_conditional

theorem measurePreserving_samplingError {v : J → ℝ≥0} (hv : ∀ i, 0 < v i) (t : J → ℝ)
    {σ : ℝ} (hs : σ ≠ 0) :
    MeasurePreserving (samplingError v t σ)
      (sequenceExperiment (fun _ => squared σ) t) (sampling v t σ) := by
  have hm : Measurable (samplingError v t σ) := by unfold samplingError center;fun_prop
  refine ⟨hm,?_⟩
  change (sequenceLaw t (fun _ => squared σ)).map _ = _
  have h := measurePreserving_affine t (fun _ => σ)
  rw [← h.map_eq,Measure.map_map hm h.measurable]
  have he : samplingError v t σ ∘ affine t (fun _ => σ) =
      affine (fun i => drift (v i) (t i) σ) (fun i => gain (v i) σ) := by
    funext x i
    exact gain_eq_drift (hv i) (t i) (x i) hs
  rw [he]
  exact (measurePreserving_affine _ _).map_eq

theorem squared_eq_shrinkVariance (v : ℝ≥0) (σ : ℝ) :
    squared (σ * √(gain v σ)) = shrinkVariance v (squared σ) := by
  apply NNReal.eq
  change (σ * √(gain v σ))^2 = _
  rw [mul_pow,sq_sqrt (gain_mem_Icc_zero v σ).1,gain_eq,shrinkVariance,
    NNReal.coe_div,NNReal.coe_add,NNReal.coe_mul]
  change σ^2*((v:ℝ)/((v:ℝ)+σ^2)) = (v:ℝ)*σ^2/((v:ℝ)+σ^2)
  ring

theorem measurePreserving_posteriorError (v : J → ℝ≥0) {σ : ℝ} (hs : σ ≠ 0) (y : J → ℝ) :
    MeasurePreserving (posteriorError v σ y)
      (sequencePosterior (fun _ => 0) v (fun _ => squared σ) y) (conditional v σ) := by
  have hm : Measurable (posteriorError v σ y) := by unfold posteriorError;fun_prop
  refine ⟨hm,?_⟩
  change (sequenceLaw (fun i => shrinkMean 0 (v i) (squared σ) (y i))
    (fun i => shrinkVariance (v i) (squared σ))).map _ = _
  have he : (fun i => shrinkMean 0 (v i) (squared σ) (y i)) = center v σ y := by
    funext i
    simp [center,gain,shrinkMean]
  have h := measurePreserving_affine (center v σ y) (fun i => σ*√(gain (v i) σ))
  simp_rw [squared_eq_shrinkVariance] at h
  rw [he,← h.map_eq,Measure.map_map hm h.measurable]
  have hf : posteriorError v σ y ∘ affine (center v σ y) (fun i => σ*√(gain (v i) σ)) =
      affine (fun _ => 0) (fun i => √(gain (v i) σ)) := by
    funext x i
    simp only [Function.comp_apply,posteriorError,affine,add_sub_cancel_left,zero_add]
    field_simp
  rw [hf]
  exact (measurePreserving_affine _ _).map_eq

end NonparametricBayes.WhiteNoise
