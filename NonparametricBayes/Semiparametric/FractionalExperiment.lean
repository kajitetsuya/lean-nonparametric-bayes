/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CorrectedInterval
public import NonparametricBayes.Semiparametric.FractionalLaplace
public import NonparametricBayes.Fractional.FractionalRisk
public import NonparametricBayes.Posterior.RandomMeasure

/-! # From the likelihood expansion to the posterior quantile input
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2 and (25), PDF pp. 8 and 19. This specializes the general filter to an observation in each experiment. The prior and the likelihood can both vary with n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- The law of the functional `ψ` under the fractional posterior with power `a`. -/
def scalarKernel (ρ : Measure X) [IsProbabilityMeasure ρ] {w : Y → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a : ℝ) {ψ : X → ℝ} (_ : Measurable ψ) :
    Kernel Y ℝ :=
  (updateKernel ρ (poweredWeights w a) (measurable_poweredWeights hw a) (Kernel.const Y ρ)).map ψ

theorem isMarkovKernel_scalarKernel (ρ : Measure X) [IsProbabilityMeasure ρ] {w : Y → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a : ℝ) {ψ : X → ℝ} (hf : Measurable ψ) :
    IsMarkovKernel (scalarKernel ρ hw a hf) :=
  Kernel.IsMarkovKernel.map _ hf

attribute [instance] isMarkovKernel_scalarKernel

theorem scalarKernel_apply (ρ : Measure X) [IsProbabilityMeasure ρ] {w : Y → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a : ℝ) {ψ : X → ℝ} (hf : Measurable ψ)
    (y : Y) : scalarKernel ρ hw a hf y = (posterior ρ (w y) a ρ).map ψ := by
  rw [scalarKernel,Kernel.map_apply _ hf]
  rfl

theorem scalar_law_eq (ρ : Measure X) [IsProbabilityMeasure ρ] {w : Y → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a : ℝ) {ψ : X → ℝ} (hf : Measurable ψ)
    (y : Y) (s m : ℝ) :
    law (scalarKernel ρ hw a hf y) (scaled_measurable s m) =
      law (posterior ρ (w y) a ρ) ((scaled_measurable s m).comp hf) := by
  apply Subtype.ext
  change (scalarKernel ρ hw a hf y).map (scaled s m) =
    (posterior ρ (w y) a ρ).map (scaled s m ∘ ψ)
  rw [scalarKernel_apply,Measure.map_map (scaled_measurable _ _) hf]

theorem measurable_scalar (ρ : Measure X) [IsProbabilityMeasure ρ] {w : Y → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a : ℝ) {ψ : X → ℝ} (hf : Measurable ψ) :
    Measurable (fun y => law (posterior ρ (w y) a ρ) hf) := by
  let K := scalarKernel ρ hw a hf
  have he : (fun y => law (posterior ρ (w y) a ρ) hf) =
      fun y => (⟨K y,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    funext y
    exact Subtype.ext (scalarKernel_apply ρ hw a hf y).symm
  rw [he]
  exact measurable_randomMeasure_of_kernel K

end NonparametricBayes.FractionalPosterior
