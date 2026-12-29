/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.PartitionSupport
public import NonparametricBayes.Dirichlet.ProcessBeta
public import Mathlib.MeasureTheory.Measure.Support

/-! # Weak support of the Dirichlet process
GV (2017), Theorem 4.15, pp. 73–74, weak topology clause.
A target need only assign zero mass to the open sets missed by the base.
There is no assertion of KL support or absolute continuity.
-/
@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {α : Measure X} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] {P : ProbabilityMeasure X}

/-- Weak support cannot include a law that charges an open set missed
by the base. This direction needs only the open-set Portmanteau bound. -/
theorem IsDirichletProcess.support_subset [HasOuterApproxClosed X]
    (h : IsDirichletProcess α D) (hp : P ∈ D.support) :
    (P : Measure X).support ⊆ α.support := by
  intro x hx
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hVU)
  refine pos_iff_ne_zero.mpr fun hz => ?_
  have hl : LowerSemicontinuous (fun q : ProbabilityMeasure X => (q : Measure X) V) :=
    lowerSemicontinuous_iff_le_liminf.mpr fun q =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hV
  have he : {q : ProbabilityMeasure X | 0 < (q : Measure X) V} ∈ 𝓝 P :=
    hl P 0 (hx V (hV.mem_nhds hxV))
  have hpos := (Measure.mem_support_iff_forall P).mp hp _ he
  exact hpos.ne' (measure_mono_null (fun q hq => (show 0 < (q : Measure X) V from hq).ne')
    (ae_iff.mp (h.ae_eval_zero_eq_zero hV.measurableSet hz)))

variable [SecondCountableTopology X]

/-- A countable determining π-system of continuity sets suffices for
membership in the weak support. -/
theorem IsDirichletProcess.mem_support_of_continuity_tests (h : IsDirichletProcess α D)
    (hp : (P : Measure X).support ⊆ α.support)
    {I : Type*} [Countable I] (S : I → Set X)
    (hs : IsPiSystem (range S)) (hm : ∀ i, MeasurableSet (S i))
    (hn : ∀ i, (P : Measure X) (frontier (S i)) = 0)
    (hb : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ i, S i ∈ 𝓝 x ∧ S i ⊆ U) :
    P ∈ D.support := by
  classical
  have hP (U : Set X) (ho : IsOpen U) (hz : α U = 0) : (P : Measure X) U = 0 := by
    by_contra hne
    obtain ⟨x,hx,hx'⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hne)
    exact ((Measure.mem_support_iff_forall x).mp (hp hx') U (ho.mem_nhds hx)).ne' hz
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨s,V,hV,hu⟩ := exists_mem_nhds_of_countable_tests S hs hm hb hU
  let e := Fintype.equivFin (↥s)
  have hpos := h.continuity_positive P hP (fun i => S (e.symm i).val)
    (fun i => hm _) (fun i => hn _) (fun i => V (e.symm i).val) (fun i => hV _)
  apply hpos.trans_le
  apply measure_mono
  intro Q hQ
  apply hu Q
  intro i hi
  simpa only [Equiv.symm_apply_apply] using hQ (e ⟨i,hi⟩)

/-- Exact weak support on second countable pseudometrizable spaces. -/
theorem IsDirichletProcess.mem_support_iff [PseudoMetrizableSpace X]
    (h : IsDirichletProcess α D) :
    P ∈ D.support ↔ (P : Measure X).support ⊆ α.support := by
  classical
  refine ⟨h.support_subset, fun hp => ?_⟩
  obtain ⟨C,hc,ht,hb⟩ := exists_continuity_basis (P : Measure X)
  have : Countable (↥C) := hc.to_subtype
  let S := fun s : Finset (↥C) => ⋂ i ∈ s, i.val
  apply h.mem_support_of_continuity_tests hp S
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t, by ext x; simp [S]; grind⟩
  · intro s
    exact MeasurableSet.biInter s.countable_toSet fun i _ => (ht.isOpen i.property).measurableSet
  · exact measure_frontier_iInter_eq_zero _ (fun i : ↥C => i.val) (fun i => hb _ i.property)
  · intro U hU x hx
    obtain ⟨V,hV,hxV,hVU⟩ := ht.exists_subset_of_mem_open hx hU
    refine ⟨{⟨V,hV⟩}, ?_⟩
    have he : S {⟨V,hV⟩} = V := by
      ext z
      simp only [S, mem_iInter, Finset.mem_singleton, forall_eq]
    rw [he]
    exact ⟨(ht.isOpen hV).mem_nhds hxV,hVU⟩

end NonparametricBayes
