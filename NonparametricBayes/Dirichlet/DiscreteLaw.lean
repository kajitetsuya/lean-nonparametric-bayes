/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # A measurable set of discrete probability measures
GV (2017), Theorem 4.14, p. 73. A measurable diagonal suffices.
We use countably many point masses, with no topology or enumeration
specified as part of the event.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X]

/-- Carried by a countable set of points. -/
def CountablySupported (p : ProbabilityMeasure X) : Prop :=
  ∃ s : Set X, s.Countable ∧ (p : Measure X) sᶜ = 0

theorem countablySupported_iff [MeasurableSingletonClass X] (p : ProbabilityMeasure X) :
    CountablySupported p ↔ (p : Measure X) {x | 0 < (p : Measure X) {x}}ᶜ = 0 := by
  constructor
  · rintro ⟨s,hs,hp⟩
    let t := {x ∈ s | (p : Measure X) {x} = 0}
    have ht : t.Countable := hs.mono (fun _ hx => hx.1)
    have hz : (p : Measure X) t = 0 := by
      rw [← biUnion_of_singleton t]
      exact measure_biUnion_null_iff ht |>.mpr (fun _ hx => hx.2)
    refine measure_mono_null ?_ (measure_union_null hp hz)
    intro x hx
    by_cases he : x ∈ s
    · exact Or.inr ⟨he, le_antisymm (le_of_not_gt hx) bot_le⟩
    exact Or.inl he
  · intro h
    refine ⟨_, Measure.countable_meas_pos_of_disjoint_iUnion (fun i => measurableSet_singleton i)
      (fun _ _ hij => disjoint_singleton.mpr hij), h⟩

variable [MeasurableEq X]

/-- A moving singleton is measurable jointly with the probability law. -/
theorem measurable_singleton_mass :
    Measurable (fun z : ProbabilityMeasure X × X => (z.1 : Measure X) {z.2}) := by
  let K : Kernel (ProbabilityMeasure X × X) X := (sampleOnce X).comap Prod.fst measurable_fst
  let s : Set ((ProbabilityMeasure X × X) × X) := {p | p.2 = p.1.2}
  have hs : MeasurableSet s := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := K) hs

/-- The event that a probability measure is carried by a countable set
is measurable in the evaluation sigma algebra. -/
theorem measurableSet_countablySupported :
    MeasurableSet {p : ProbabilityMeasure X | CountablySupported p} := by
  have ht : MeasurableSet {z : ProbabilityMeasure X × X | 0 < (z.1 : Measure X) {z.2}} :=
    measurableSet_lt measurable_const measurable_singleton_mass
  have hm : Measurable (fun p : ProbabilityMeasure X =>
      (p : Measure X) {x | 0 < (p : Measure X) {x}}ᶜ) :=
    Kernel.measurable_kernel_prodMk_left (κ := sampleOnce X) ht.compl
  simp only [countablySupported_iff]
  exact measurableSet_eq_fun hm measurable_const

end NonparametricBayes
