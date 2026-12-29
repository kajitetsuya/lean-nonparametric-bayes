/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.WeakBorel

/-! # Countable continuity bases and weak neighborhoods
For the support problem in GV (2017), Theorem 4.15, pp. 73–74.
A neighborhood of the target can be controlled by finitely many mass
evaluations on sets whose boundary is null for the target.
-/
@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

theorem measure_frontier_iInter_eq_zero (P : Measure X) {I : Type*} (S : I → Set X)
    (hs : ∀ i, P (frontier (S i)) = 0) (s : Finset I) :
    P (frontier (⋂ i ∈ s, S i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    apply measure_mono_null _ (measure_union_null (hs i) ih)
    exact (frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Turn a weak neighborhood into finitely many simultaneous coordinate
neighborhoods, for any countable determining system. -/
theorem exists_mem_nhds_of_countable_tests {I : Type*} [Countable I] (S : I → Set X)
    (hs : IsPiSystem (range S)) (hm : ∀ i, MeasurableSet (S i))
    (hb : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ i, S i ∈ 𝓝 x ∧ S i ⊆ U)
    {P : ProbabilityMeasure X} {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 P) :
    ∃ (s : Finset I) (V : I → Set ℝ≥0), (∀ i, V i ∈ 𝓝 (P (S i))) ∧
      ∀ Q : ProbabilityMeasure X, (∀ i ∈ s, Q (S i) ∈ V i) → Q ∈ U := by
  classical
  let e := fun (Q : ProbabilityMeasure X) (i : I) => Q (S i)
  let weak : TopologicalSpace (ProbabilityMeasure X) := inferInstance
  let t := TopologicalSpace.induced e inferInstance
  have hsec : @SecondCountableTopology (ProbabilityMeasure X) t := secondCountableTopology_induced _ _ e
  have hfst : @FirstCountableTopology (ProbabilityMeasure X) t :=
    @SecondCountableTopology.to_firstCountableTopology _ t hsec
  have hgen : (@nhds _ t P).IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable _ t hfst P
  have ht : Tendsto id (@nhds _ t P) (@nhds _ weak P) := by
    apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem (μ := id) (ν := P) (l := @nhds _ t P)
    · rintro _ ⟨i,rfl⟩
      exact hm i
    · intro A hA x hx
      obtain ⟨i,hi⟩ := hb A hA x hx
      exact ⟨_, mem_range_self i, hi⟩
    · rintro _ ⟨i,rfl⟩
      have hh : @Continuous _ _ t _ e := continuous_induced_dom
      exact ((continuous_apply i).comp hh).tendsto P
  have h : U ∈ @nhds _ t P := ht hU
  unfold t at h
  rw [nhds_induced, mem_comap] at h
  obtain ⟨W,hW,hw⟩ := h
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨A,hA,V,hV,he⟩ := hW
  refine ⟨hA.toFinset,V,hV,fun Q hq => hw ?_⟩
  exact he (show e Q ∈ A.pi V from fun i hi => hq i (hA.mem_toFinset.mpr hi))

/-- A countable basis tailored to one measure. -/
theorem exists_continuity_basis [PseudoMetrizableSpace X] (P : Measure X) [SFinite P] :
    ∃ C : Set (Set X), C.Countable ∧ IsTopologicalBasis C ∧ ∀ s ∈ C, P (frontier s) = 0 := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let A := {s : Set X | IsOpen s ∧ P (frontier s) = 0}
  have ha : IsTopologicalBasis A := by
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => by exact h.1)
    intro x U hx hu
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hu x hx
    obtain ⟨r,hr,he⟩ := exists_null_frontier_thickening P {x} hε
    rw [Metric.thickening_singleton] at he
    exact ⟨Metric.ball x r, ⟨Metric.isOpen_ball, he⟩, Metric.mem_ball_self hr.1,
      (Metric.ball_subset_ball hr.2.le).trans hb⟩
  obtain ⟨C,hC,hc,ht⟩ := ha.exists_countable
  exact ⟨C,hc,ht,fun s hs => (hC hs).2⟩

end NonparametricBayes
