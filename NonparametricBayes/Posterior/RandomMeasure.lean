/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Basic

/-! # Measurability of random probability measures
GV (2017), §3.1 and Appendix A, pp. 25–26 and 507–515. The two inclusions
between weak Borel sets and evaluation sets have different assumptions.
-/
@[expose] public section
open BoundedContinuousFunction MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Evaluations on any generating π-system suffice to define a random
probability measure. Compare GV Appendix A. -/
theorem measurable_randomMeasure_of_generator {C : Set (Set X)}
    (hc : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {F : Ω → ProbabilityMeasure X} (h : ∀ s ∈ C, Measurable (fun ω => (F ω : Measure X) s)) :
    Measurable F := by
  have he : Measurable (fun ω => (F ω : Measure X)) :=
    Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hc hpi h
  exact he.subtype_mk (h := fun ω => (F ω).property)

/-- A measurable probability-valued map and a Markov kernel are interchangeable. -/
def kernelOfRandomMeasure (F : Ω → ProbabilityMeasure X) (hF : Measurable F) : Kernel Ω X where
  toFun ω := F ω
  measurable' := measurable_subtypeVal.comp hF

instance (F : Ω → ProbabilityMeasure X) (hF : Measurable F) :
    IsMarkovKernel (kernelOfRandomMeasure F hF) where
  isProbabilityMeasure ω := (F ω).property

theorem measurable_randomMeasure_of_kernel (K : Kernel Ω X) [IsMarkovKernel K] :
    Measurable (fun ω => (⟨K ω, inferInstance⟩ : ProbabilityMeasure X)) :=
  K.measurable.subtype_mk

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Characterize the weak topology as the initial topology of integration
against nonnegative bounded continuous test functions. -/
theorem weak_eq_induced_tests :
    (inferInstance : TopologicalSpace (ProbabilityMeasure X)) =
      ⨅ f : X →ᵇ ℝ≥0, TopologicalSpace.induced
        (fun μ : ProbabilityMeasure X => ∫⁻ x, f x ∂(μ : Measure X))
        (inferInstance : TopologicalSpace ℝ≥0∞) := by
  apply TopologicalSpace.ext_iff_nhds.mpr
  intro μ
  rw [nhds_iInf]
  conv_rhs => simp only [nhds_induced]
  apply le_antisymm
  · apply tendsto_id'.mp
    apply tendsto_iInf.mpr
    intro f
    apply tendsto_comap_iff.mpr
    exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp
      (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id)) f
  · apply tendsto_id'.mp
    apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    let g := fun h : X →ᵇ ℝ≥0 => fun ν : ProbabilityMeasure X => ∫⁻ x, h x ∂(ν : Measure X)
    let L := fun h => Filter.comap (g h) (𝓝 (g h μ))
    exact (tendsto_comap_iff (f := id) (g := g f)).mp (tendsto_id'.mpr (iInf_le L f))

/-- Every weak Borel set is measurable for evaluation, as soon as the
weak topology is second countable. The underlying space need not be Polish. -/
theorem weak_borel_le_evaluation [SecondCountableTopology (ProbabilityMeasure X)] :
    borel (ProbabilityMeasure X) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure X)) := by
  let t := fun f : X →ᵇ ℝ≥0 => TopologicalSpace.induced
    (fun μ : ProbabilityMeasure X => ∫⁻ x, f x ∂(μ : Measure X))
      (inferInstance : TopologicalSpace ℝ≥0∞)
  have ht : (inferInstance : TopologicalSpace (ProbabilityMeasure X)) =
      TopologicalSpace.generateFrom (⋃ f, {s | IsOpen[t f] s}) :=
    weak_eq_induced_tests.trans (generateFrom_iUnion_isOpen t).symm
  rw [borel_eq_generateFrom_of_subbasis ht]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  obtain ⟨f, hf⟩ := mem_iUnion.mp hs
  obtain ⟨u, hu, rfl⟩ := hf
  have hm : Measurable (fun μ : ProbabilityMeasure X => ∫⁻ x, f x ∂(μ : Measure X)) :=
    (Measure.measurable_lintegral (by fun_prop : Measurable (fun x => (f x : ℝ≥0∞)))).comp
      measurable_subtypeVal
  exact hm hu.measurableSet

section
variable [BorelSpace X] [HasOuterApproxClosed X]

/-- Every evaluation is weak-Borel measurable. Only the Portmanteau regularity
condition on the base space is used in this direction (GV A.5, p. 509). -/
theorem evaluation_le_weak_borel :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤ borel (ProbabilityMeasure X) := by
  suffices ht : @Measurable (ProbabilityMeasure X) (ProbabilityMeasure X)
      (borel (ProbabilityMeasure X)) inferInstance id from fun _ hs => ht hs
  refine @measurable_randomMeasure_of_generator X (ProbabilityMeasure X) _
    (borel (ProbabilityMeasure X)) {s : Set X | IsOpen s}
    BorelSpace.measurable_eq isPiSystem_isOpen id ?_
  intro s hs
  let _ : MeasurableSpace (ProbabilityMeasure X) := borel _
  have : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have hl : LowerSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) s) := by
    exact lowerSemicontinuous_iff_le_liminf.mpr fun μ =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hs
  exact hl.measurable

/-- The evaluation and weak Borel sigma algebras coincide under separate
regularity and countability hypotheses. No change of global instances. -/
theorem evaluation_eq_weak_borel [SecondCountableTopology (ProbabilityMeasure X)] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) = borel (ProbabilityMeasure X) :=
  le_antisymm evaluation_le_weak_borel weak_borel_le_evaluation

end
end NonparametricBayes
