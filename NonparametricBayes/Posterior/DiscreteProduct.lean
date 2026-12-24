/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Product sampling kernels on discrete spaces (GV 2017, §§1.3, 8.3.1) -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Countable (X i)]
    [∀ i, MeasurableSingletonClass (X i)]

/-- Independent, possibly heterogeneous discrete observations under a shared parameter.
The parameter space need not be discrete. -/
def discreteProduct (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel Θ (∀ i, X i) where
  toFun θ := Measure.pi fun i => K i θ
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [← Measure.tsum_indicator_apply_singleton _ s hs]
    apply Measurable.tsum
    intro x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, Measure.pi_singleton]
      exact Finset.measurable_prod _ fun i _ => (K i).measurable_coe (measurableSet_singleton _)
    · simp only [indicator_of_notMem hx]
      exact measurable_const

@[simp] theorem discreteProduct_apply (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)]
    (θ : Θ) : discreteProduct K θ = Measure.pi (fun i => K i θ) := rfl

instance (K : ∀ i, Kernel Θ (X i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (discreteProduct K) where
  isProbabilityMeasure θ := by rw [discreteProduct_apply]; infer_instance

end NonparametricBayes
