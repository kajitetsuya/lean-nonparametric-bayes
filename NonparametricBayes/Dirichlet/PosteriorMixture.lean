/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessMixture
public import NonparametricBayes.Dirichlet.BayesianBootstrap
public import NonparametricBayes.Dirichlet.FinitePosterior

/-! # Dirichlet posterior as a prior and bootstrap mixture
GV (2017), §§4.1 and 4.7, and Proposition G.10, p. 567.
The mixture involves an independent beta variable, a draw from the
original process and an independent Bayesian bootstrap draw.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X I : Type*} [MeasurableSpace X] [Fintype I]
    {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- The mixture representation for any law with the specified updated base.
The distinguished index only supplies a fallback on a null set of weights. -/
theorem IsDirichletProcess.weightedUpdate_eq_bootstrap_mixture (h : IsDirichletProcess α D)
    (x : I → X) (i : I) {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q) :
    Q = betaProcessMixture D (bayesianBootstrap x i) (α.real univ) (Fintype.card I) := by
  let β := ∑ j, Measure.dirac (x j)
  have hk : IsDirichletProcess β (bayesianBootstrap x i) := isDirichletProcess_bootstrap x i
  have hp : IsProbabilityMeasure (betaProcessMixture D (bayesianBootstrap x i) (α.real univ) (β.real univ)) :=
    isProbabilityMeasure_betaProcessMixture (D := D) (Q := bayesianBootstrap x i)
    (ENNReal.toReal_pos h.1 (measure_ne_top _ _)) (ENNReal.toReal_pos hk.1 (measure_ne_top _ _))
  have he : β.real univ = Fintype.card I := by simp [β, Measure.real]
  rw [← he]
  exact hq.unique (h.beta_mixture hk)

/-- A measurable posterior version, for every nonempty finite index type.
The formula holds at every data vector even when singletons have predictive
mass zero. For the empty sample use the unchanged prior. -/
theorem IsDirichletProcess.posterior_bootstrap (h : IsDirichletProcess α D) (i : I) :
    ∃ (R : Kernel (I → X) (ProbabilityMeasure X)) (_hR : IsMarkovKernel R),
      IsPosterior D (finiteExperiment (fun _ : I => sampleOnce X)) R ∧
      ∀ x, R x = betaProcessMixture D (bayesianBootstrap x i) (α.real univ) (Fintype.card I) := by
  obtain ⟨R,hR,hP,hD⟩ := h.posterior_finite I
  exact ⟨R,hR,hP,fun x => h.weightedUpdate_eq_bootstrap_mixture x i (hD x)⟩

end NonparametricBayes
