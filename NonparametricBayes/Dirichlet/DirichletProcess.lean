/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Dirichlet
public import NonparametricBayes.Posterior.RandomMeasureLaw

/-!
# Dirichlet processes via finite partitions
GV (2017), Definition 4.1, p. 59. The partition index can be any small
finite type with measurable singletons. A measurable label map describes
all fibers including empty ones. No topological assumptions are imposed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X]

/-- Finite-dimensional evaluation at the fibers of a partition. -/
def partitionVector {I : Type*} (f : X → I) (p : ProbabilityMeasure X) (i : I) : ℝ :=
  (p : Measure X).real (f ⁻¹' {i})

/-- Shape vector induced on a finite partition by the base measure. -/
def partitionShape {I : Type*} (f : X → I) (α : Measure X) (i : I) : ℝ≥0 :=
  (α (f ⁻¹' {i})).toNNReal

theorem measurable_partitionVector {I : Type*} [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : X → I} (hf : Measurable f) :
    Measurable (partitionVector f) := by
  apply Measurable.of_eval
  intro i
  exact ((Measure.measurable_coe (hf (measurableSet_singleton i))).comp
    measurable_subtypeVal).ennreal_toReal

theorem partitionShape_total_eq {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : X → I} (hf : Measurable f)
    (α : Measure X) [IsFiniteMeasure α] :
    ((∑ i, partitionShape f α i : ℝ≥0) : ℝ≥0∞) = α univ := by
  rw [ENNReal.ofNNReal_finsetSum]
  simp only [partitionShape, ENNReal.coe_toNNReal (measure_ne_top α _)]
  rw [sum_measure_preimage_singleton _ (fun i _ => hf (measurableSet_singleton i))]
  simp

/-- A Dirichlet process law, specified on finite partitions. This is a predicate
on a genuine probability law on countably additive measures. -/
def IsDirichletProcess (α : Measure X) [IsFiniteMeasure α]
    (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D] : Prop :=
  α univ ≠ 0 ∧ ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (f : X → I), Measurable f → D.map (partitionVector f) = dirichletLaw (partitionShape f α)

/-- All cell masses are simultaneously positive exactly on the non-null cells
of any one finite partition. Exceptional sets may depend on the partition. -/
theorem IsDirichletProcess.onFace {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    (hd : IsDirichletProcess α D) {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : X → I} (hf : Measurable f) :
    ∀ᵐ p ∂D, OnFace (partitionShape f α) (partitionVector f p) := by
  have ha : ∃ i, 0 < partitionShape f α i := by
    by_contra! h
    have hz : ∑ i, partitionShape f α i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) bot_le
    have he := partitionShape_total_eq hf α
    rw [hz, ENNReal.coe_zero] at he
    exact hd.1 he.symm
  have h := dirichletLaw_onFace ha
  rw [← hd.2 I f hf, ae_map_iff (measurable_partitionVector hf).aemeasurable
    (measurableSet_onFace _)] at h
  exact h

end NonparametricBayes
