/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomMeasure

/-!
# A countable evaluation topology suffices
GV (2017), Proposition A.5(i)–(ii), p. 509. The second countability used
below is that of the underlying observation space, not of the space of laws.
-/
@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Weak Borel sets are measurable w.r.t. all evaluations, by first imposing
the finer topology of convergence on a countable determining π-system. -/
theorem weak_borel_le_of_countable_tests {I : Type*} [Countable I] (S : I → Set X)
    (hs : IsPiSystem (range S)) (hm : ∀ i, MeasurableSet (S i))
    (hb : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ i, S i ∈ 𝓝 x ∧ S i ⊆ U) :
    borel (ProbabilityMeasure X) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure X)) := by
  let e := fun (P : ProbabilityMeasure X) (i : I) => P (S i)
  have he : Measurable e := by
    apply Measurable.of_eval
    intro i
    exact ((Measure.measurable_coe (hm i)).comp measurable_subtypeVal).ennreal_toNNReal
  let weak : TopologicalSpace (ProbabilityMeasure X) := inferInstance
  let t := TopologicalSpace.induced e inferInstance
  have ht : @SecondCountableTopology (ProbabilityMeasure X) t :=
    secondCountableTopology_induced _ _ _
  have hcont : @Continuous (ProbabilityMeasure X) (ProbabilityMeasure X) t weak id := by
    apply (@continuous_iff_continuousAt _ _ t weak id).mpr
    intro P
    have hsec : @FirstCountableTopology (ProbabilityMeasure X) t :=
      @SecondCountableTopology.to_firstCountableTopology _ t ht
    have hgen : (@nhds _ t P).IsCountablyGenerated := @FirstCountableTopology.nhds_generated_countable _ t hsec P
    change Tendsto id (@nhds _ t P) (@nhds _ weak P)
    apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem
      (μ := id) (ν := P) (l := @nhds _ t P)
    · rintro _ ⟨i,rfl⟩
      exact hm i
    · intro U hU x hx
      obtain ⟨i,hi⟩ := hb U hU x hx
      exact ⟨_, mem_range_self i, hi⟩
    · rintro _ ⟨i,rfl⟩
      have hh : @Continuous _ _ t _ e := continuous_induced_dom
      exact ((continuous_apply i).comp hh).tendsto P
  apply MeasurableSpace.generateFrom_le
  intro s hs'
  have ho : IsOpen[t] s := (@continuous_def _ _ t weak id).mp hcont s hs'
  have hmeas : MeasurableSet[@borel _ t] s := MeasurableSpace.measurableSet_generateFrom ho
  rw [show t = TopologicalSpace.induced e _ from rfl, borel_comap] at hmeas
  rw [← BorelSpace.measurable_eq (α := I → ℝ≥0)] at hmeas
  exact he.comap_le _ hmeas

/-- Finite intersections of basic open sets are a countable determining
π-system. No metrizability assumption on the space of laws is required. -/
theorem weak_borel_le_of_secondCountable :
    borel (ProbabilityMeasure X) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure X)) := by
  classical
  let I := ↥(countableBasis X)
  let S := fun s : Finset I => ⋂ i ∈ s, (i.val : Set X)
  apply weak_borel_le_of_countable_tests S
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t, by ext x; simp [S]; grind⟩
  · intro s
    exact MeasurableSet.biInter s.countable_toSet (fun i _ =>
      (isOpen_of_mem_countableBasis i.property).measurableSet)
  · intro U hU x hx
    obtain ⟨V,hV,hxV,hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hU
    refine ⟨{⟨V,hV⟩}, ?_⟩
    simpa [S] using And.intro ((isOpen_of_mem_countableBasis hV).mem_nhds hxV) hVU

/-- GV A.5(i). The Giry evaluation sigma algebra equals the Borel sigma
algebra of weak convergence. -/
theorem weak_borel_eq_evaluation [BorelSpace X] [HasOuterApproxClosed X] :
    borel (ProbabilityMeasure X) = (inferInstance : MeasurableSpace (ProbabilityMeasure X)) :=
  le_antisymm weak_borel_le_of_secondCountable evaluation_le_weak_borel

end NonparametricBayes
