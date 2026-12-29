/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomMeasure

/-! # Uniqueness from the finite-dimensional evaluations
GV (2017), Proposition A.5(a), p. 509. A generating π-system suffices
on any measurable base space. No topology is needed for this statement.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X]

/-- A coordinate and a Borel test set for its mass. -/
abbrev MassTest (C : Set (Set X)) := ↥C × {s : Set ℝ≥0∞ // MeasurableSet s}

/-- Finite intersection of evaluation events. Repeated coordinates are allowed. -/
def massCylinder {C : Set (Set X)} (F : Finset (MassTest C)) : Set (ProbabilityMeasure X) :=
  ⋂ i ∈ F, {P | (P : Measure X) i.1.val ∈ i.2.val}

theorem massCylinder_piSystem (C : Set (Set X)) : IsPiSystem (range (massCylinder (C := C))) := by
  classical
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s ∪ t, by ext P; simp [massCylinder]; grind⟩

/-- Evaluation cylinders on a generating π-system generate the entire measurable structure. -/
theorem generateFrom_range_massCylinder {C : Set (Set X)}
    (hc : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      MeasurableSpace.generateFrom (range (massCylinder (C := C))) := by
  classical
  let m := MeasurableSpace.generateFrom (range (massCylinder (C := C)))
  apply le_antisymm
  · suffices h : @Measurable (ProbabilityMeasure X) (ProbabilityMeasure X)
        m (ProbabilityMeasure.instMeasurableSpace) id from fun _ hs => h hs
    refine @measurable_randomMeasure_of_generator X (ProbabilityMeasure X) _ m C hc hpi id ?_
    intro s hs U hU
    let i : MassTest C := (⟨s,hs⟩,⟨U,hU⟩)
    have he : MeasurableSet[m] (massCylinder {i}) :=
      MeasurableSpace.measurableSet_generateFrom (mem_range_self _)
    simpa [massCylinder, i, Set.preimage] using he
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s,rfl⟩
    apply MeasurableSet.biInter s.countable_toSet
    intro i _
    have hs : MeasurableSet i.1.val := by
      exact hc.ge _ (MeasurableSpace.measurableSet_generateFrom i.1.property)
    exact ((Measure.measurable_coe hs).comp measurable_subtypeVal) i.2.property

/-- Any two finite laws agreeing on finite joint evaluation events are equal.
The empty cylinder also checks total mass. -/
theorem randomMeasureLaw_ext {C : Set (Set X)}
    (hc : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {μ ν : Measure (ProbabilityMeasure X)} [IsFiniteMeasure μ]
    (h : ∀ F : Finset (MassTest C), μ (massCylinder F) = ν (massCylinder F)) :
    μ = ν := by
  apply ext_of_generate_finite _ (generateFrom_range_massCylinder hc hpi) (massCylinder_piSystem C)
  · rintro _ ⟨F,rfl⟩
    exact h F
  · simpa [massCylinder] using h ∅

end NonparametricBayes
