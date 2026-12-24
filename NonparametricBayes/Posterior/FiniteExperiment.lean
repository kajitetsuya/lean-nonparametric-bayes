/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Finite product kernels
Kernel construction for independent experiments as in GV (2017),
§8.1, pp. 193–198. The spaces may depend on the coordinate and need
no countability or topology.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set MeasurableSpace
namespace NonparametricBayes

variable {Θ I : Type*} [MeasurableSpace Θ] [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]

/-- Independent observations with a common parameter. -/
def finiteExperiment (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel Θ (∀ i, X i) where
  toFun θ := Measure.pi (fun i => K i θ)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ => (K i).measurable_coe (hs i (mem_univ i)))

instance (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (finiteExperiment K) where
  isProbabilityMeasure θ := by
    change IsProbabilityMeasure (Measure.pi (fun i => K i θ))
    infer_instance

theorem finiteExperiment_apply (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)]
    (θ : Θ) : finiteExperiment K θ = Measure.pi (fun i => K i θ) := rfl

end NonparametricBayes
