/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Disintegration
public import NonparametricBayes.Dirichlet.ProcessSampler

/-! # Stationarity of the reinforcement step
GV (2017), Lemma 4.13, p. 73, with weights represented through independent
gamma variables. This direction follows from disintegration, on arbitrary
measurable spaces.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Drawing data from the predictive law and resampling from the posterior
returns the prior. The original prior need only be finite. -/
theorem IsPosterior.resample_eq {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (h : IsPosterior π K R) : R ∘ₘ (K ∘ₘ π) = π := by
  ext s hs
  rw [Measure.bind_apply hs R.aemeasurable]
  simpa using h.integrate_eq hs (b := fun _ => 1) measurable_const

variable {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Mixing the updated law over an observation drawn from the normalized
base leaves the initial process law unchanged. -/
theorem IsDirichletProcess.stationary_eq (h : IsDirichletProcess α D) :
    reinforceKernel D (α univ).toNNReal 1 ∘ₘ ((α univ)⁻¹ • α) = D := by
  have he : sampleOnce X ∘ₘ D = (α univ)⁻¹ • α := by
    ext s hs
    rw [h.measure_bind_sampleOnce_eq hs, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [← he]
  exact h.sampler_isPosterior.resample_eq

end NonparametricBayes
