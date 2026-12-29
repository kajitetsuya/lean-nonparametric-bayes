/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletProcess

/-! # Identification from finite partitions
GV (2017), Proposition A.5(b), p. 509. Finite lists of possibly overlapping
sets are refined by their entire membership pattern. This proof needs no
topology and is independent of the choice of Dirichlet shapes.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X]

/-- Recover the probabilities of overlapping events from a common refinement. -/
theorem sum_ofReal_partitionVector_eq {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : X → I} (hf : Measurable f)
    (s : Finset I) (p : ProbabilityMeasure X) :
    (∑ j ∈ s, ENNReal.ofReal (partitionVector f p j)) = (p : Measure X) (f ⁻¹' ↑s) := by
  simp only [partitionVector, ofReal_measureReal (measure_ne_top _ _)]
  exact sum_measure_preimage_singleton s (fun j _ => hf (measurableSet_singleton j))

/-- Joint evaluation laws agree when all finite partition laws agree. -/
theorem joint_evaluation_eq {μ ν : Measure (ProbabilityMeasure X)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
      (f : X → I), Measurable f → μ.map (partitionVector f) = ν.map (partitionVector f))
    {k : ℕ} (S : Fin k → Set X) (hs : ∀ i, MeasurableSet (S i)) :
    μ.map (fun (p : ProbabilityMeasure X) i => (p : Measure X) (S i)) = ν.map (fun (p : ProbabilityMeasure X) i => (p : Measure X) (S i)) := by
  classical
  let f := fun x i => if x ∈ S i then true else false
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (hs i) measurable_const measurable_const
  let T := fun i : Fin k => Finset.univ.filter (fun y : Fin k → Bool => y i = true)
  let g := fun (p : (Fin k → Bool) → ℝ) i => ∑ y ∈ T i, ENNReal.ofReal (p y)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).ennreal_ofReal
  have he : (fun (p : ProbabilityMeasure X) i => (p : Measure X) (S i)) =
      g ∘ partitionVector f := by
    funext p i
    have hi : f ⁻¹' (T i : Set (Fin k → Bool)) = S i := by ext x; simp [T,f]
    exact ((sum_ofReal_partitionVector_eq hf (T i) p).trans (by rw [hi])).symm
  rw [he, ← Measure.map_map hg (measurable_partitionVector hf),
    ← Measure.map_map hg (measurable_partitionVector hf), h _ f hf]

/-- A law on countably additive probabilities is uniquely specified by its
finite partition distributions, including partitions with empty cells. -/
theorem law_ext_partitions {μ ν : Measure (ProbabilityMeasure X)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
      (f : X → I), Measurable f → μ.map (partitionVector f) = ν.map (partitionVector f)) :
    μ = ν := by
  classical
  apply randomMeasureLaw_ext MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
  intro F
  let e := Fintype.equivFin (↥F)
  let S := fun i => (e.symm i).val.1.val
  have hs (i) : MeasurableSet (S i) := (e.symm i).val.1.property
  let U := fun i => (e.symm i).val.2.val
  have hu (i) : MeasurableSet (U i) := (e.symm i).val.2.property
  let g := fun (p : ProbabilityMeasure X) i => (p : Measure X) (S i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    (Measure.measurable_coe (hs i)).comp measurable_subtypeVal
  have he : massCylinder F = g ⁻¹' (Set.univ.pi U) := by
    ext p
    simp only [massCylinder, mem_iInter, mem_ofPred_eq, mem_preimage, mem_pi, mem_univ, forall_true_left]
    constructor
    · exact fun hp i => hp _ (e.symm i).property
    · intro hp u hu'
      have hh := hp (e ⟨u,hu'⟩)
      simpa only [g, S, U, Equiv.symm_apply_apply] using hh
  rw [he, ← Measure.map_apply hg (MeasurableSet.univ_pi hu),
    ← Measure.map_apply hg (MeasurableSet.univ_pi hu)]
  exact congrArg (fun m : Measure (Fin (Fintype.card (↥F)) → ℝ≥0∞) => m (Set.univ.pi U)) (joint_evaluation_eq h S hs)

/-- Uniqueness of the Dirichlet process law, conditional on existence. -/
theorem IsDirichletProcess.unique {α : Measure X} [IsFiniteMeasure α]
    {μ ν : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsDirichletProcess α μ) (hν : IsDirichletProcess α ν) : μ = ν := by
  apply law_ext_partitions
  intro I _ _ _ f hf
  exact (hμ.2 I f hf).trans (hν.2 I f hf).symm

end NonparametricBayes
