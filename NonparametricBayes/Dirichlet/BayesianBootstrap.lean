/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.AtomicProcess
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import Mathlib.Probability.Distributions.Exponential

/-! # Bayesian bootstrap from exponential weights
GV (2017), §4.7, p. 95. Repeated observations are aggregated automatically.
The law is a Dirichlet process based on the unnormalized counting measure
of the sample. No improper prior or limiting posterior is used.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Normalized independent unit exponentials produce the uniform-shape
Dirichlet law. A nonempty index set is needed for simplex support. -/
theorem exponential_proportions_eq :
    (Measure.pi (fun _ : I => expMeasure 1)).map proportions =
      dirichletLaw (fun _ : I => 1) := by
  simp [dirichletLaw, gammaCell, expMeasure]

/-- The probability law of the random weighted empirical measure. The
distinguished index is used only off the simplex. -/
def bayesianBootstrap (x : I → X) (i : I) : Measure (ProbabilityMeasure X) :=
  (Measure.pi (fun _ : I => expMeasure 1)).map
    (atomicDraw x (fun _ => 1) (x i) ∘ proportions)

theorem bayesianBootstrap_eq (x : I → X) (i : I) :
    bayesianBootstrap x i = (dirichletLaw (fun _ : I => 1)).map
      (atomicDraw x (fun _ => 1) (x i)) := by
  rw [bayesianBootstrap, ← Measure.map_map (measurable_atomicDraw _ _ _) measurable_proportions,
    exponential_proportions_eq]

instance (x : I → X) (i : I) : IsProbabilityMeasure (bayesianBootstrap x i) :=
  ⟨by rw [bayesianBootstrap_eq, Measure.map_apply (measurable_atomicDraw _ _ _) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Every measurable partition sees a Dirichlet vector with the sample
counts, allowing ties, unobserved cells, and nonmeasurable singletons. -/
theorem isDirichletProcess_bootstrap (x : I → X) (i : I) :
    IsDirichletProcess (∑ k, Measure.dirac (x k)) (bayesianBootstrap x i) := by
  classical
  let a : I → ℝ≥0 := fun _ => 1
  have ha : ∃ k, 0 < a k := ⟨i, zero_lt_one⟩
  have he : (∑ k, Measure.dirac (x k)) = atomicMass x (fun k => a k) := by
    simp [atomicMass, a]
  constructor
  · have : Nonempty I := ⟨i⟩
    simp [Fintype.card_ne_zero]
  intro J _ _ _ f hf
  rw [bayesianBootstrap_eq, Measure.map_map (measurable_partitionVector hf)
    (measurable_atomicDraw _ _ _), he, partitionShape_eq_groupMass x a hf, ← dirichletLaw_groupMass]
  exact Measure.map_congr ((dirichletLaw_onFace ha).mono
    (fun _ hw => partitionVector_eq_groupMass x a (x i) hf hw))

theorem bayesianBootstrap_independent_fallback_eq (x : I → X) (i j : I) :
    bayesianBootstrap x i = bayesianBootstrap x j :=
  (isDirichletProcess_bootstrap x i).unique (isDirichletProcess_bootstrap x j)

/-- A fresh draw from the bootstrap random probability has the ordinary
empirical distribution. -/
theorem measure_bind_bayesianBootstrap_eq (x : I → X) (i : I) {s : Set X} (hs : MeasurableSet s) :
    (sampleOnce X ∘ₘ bayesianBootstrap x i) s =
      (∑ k, Measure.dirac (x k) s) / Fintype.card I := by
  rw [(isDirichletProcess_bootstrap x i).measure_bind_sampleOnce_eq hs]
  simp

end NonparametricBayes
