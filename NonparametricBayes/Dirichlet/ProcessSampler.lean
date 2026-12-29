/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessReinforce
public import NonparametricBayes.Dirichlet.ProcessPosterior

/-! # Constructive one-step conjugacy for Dirichlet processes
GV (2017), Theorem 4.6, p. 62. Given the initial process, no separate
existence premise for updated laws or regular conditional distributions is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- A mass b at a point adds b to the corresponding partition coordinate. -/
theorem partitionShape_add_point {I : Type*} [MeasurableSpace I]
    [MeasurableSingletonClass I] [DecidableEq I] {f : X → I} (hf : Measurable f)
    (b : ℝ≥0) (x : X) :
    partitionShape f (α + b • Measure.dirac x) = insertMass (f x) (partitionShape f α, b) := by
  funext i
  rw [partitionShape, add_apply,
    ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _), smul_apply,
    Measure.dirac_apply' _ (hf (measurableSet_singleton i))]
  by_cases he : i = f x
  · subst i
    simp [insertMass, partitionShape]
  simp [insertMass, partitionShape, he, Ne.symm he]

/-- The sampler adds a point mass of arbitrary nonnegative size to the base.
The assertion holds at every point, whether or not the base charges it. -/
theorem IsDirichletProcess.reinforce (h : IsDirichletProcess α D) (b : ℝ≥0) (x : X) :
    IsDirichletProcess (α + b • Measure.dirac x)
      (reinforceKernel D (α univ).toNNReal b x) := by
  classical
  constructor
  · rw [add_apply]
    exact (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr h.1) bot_le).ne'
  intro I _ _ _ f hf
  rw [partitionShape_add_point hf]
  exact h.map_partitionVector_eq_dirichletLaw hf b x

theorem IsDirichletProcess.add_observation (h : IsDirichletProcess α D) (x : X) :
    IsDirichletProcess (α + Measure.dirac x)
      (reinforceKernel D (α univ).toNNReal 1 x) := by
  simpa only [one_smul] using h.reinforce 1 x

/-- A specified posterior on arbitrary measurable spaces, for a single draw.
All data points receive the updated law, including points of zero predictive mass. -/
theorem IsDirichletProcess.sampler_isPosterior (h : IsDirichletProcess α D) :
    IsPosterior D (sampleOnce X) (reinforceKernel D (α univ).toNNReal 1) :=
  h.isPosterior (.of_forall h.add_observation)

/-- For every posterior version, the law is updated by adding the observation
to the base, outside one predictive-null set. -/
theorem IsDirichletProcess.any_posterior
    [MeasurableSpace.CountableOrCountablyGenerated X (ProbabilityMeasure X)]
    (h : IsDirichletProcess α D) {Q : Kernel X (ProbabilityMeasure X)} [IsMarkovKernel Q]
    (hQ : IsPosterior D (sampleOnce X) Q) :
    ∀ᵐ x ∂(sampleOnce X ∘ₘ D), IsDirichletProcess (α + Measure.dirac x) (Q x) :=
  h.posterior_ae (R := reinforceKernel D (α univ).toNNReal 1) (.of_forall h.add_observation) hQ

end NonparametricBayes
