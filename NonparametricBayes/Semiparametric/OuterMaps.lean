/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.OuterLimit
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Outer limits, maps, and sets of large probability
GV (2017), Definition 6.1, pp. 123–124. Convergence in outer probability is preserved by measure preserving maps of the experiments, and it can be checked on sets whose probabilities are close to one. The second fact replaces an argument by subsequences for quantities that are bounded in probability. The sets need not be measurable.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.OuterMaps

variable {I : Type*} {X Y : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] {L : Filter I} {P : ∀ i, Measure (X i)}
  {Q : ∀ i, Measure (Y i)}

/-- A measure preserving map does not increase the outer measure of a preimage. -/
theorem preimage_le {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T} {f : S → T} (hf : MeasurePreserving f μ ν)
    (A : Set T) : μ (f ⁻¹' A) ≤ ν A := by
  refine (measure_mono (preimage_mono (subset_toMeasurable ν A))).trans_eq ?_
  rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,measure_toMeasurable]

/-- Measure preserving maps carry one outer limit to the other. -/
theorem tendsto_map {f : ∀ i, X i → Y i} (hf : ∀ i, MeasurePreserving (f i) (P i) (Q i)) :
    Tendsto (fun p : Σ i, X i => (⟨p.1,f p.1 p.2⟩ : Σ i, Y i)) (outerLimit L P) (outerLimit L Q) := fun s hs =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs (.of_forall fun _ => bot_le)
    (.of_forall fun i => preimage_le (hf i) {y | (⟨i,y⟩ : Σ i, Y i) ∉ s})

/-- The index of the experiment converges. -/
theorem tendsto_index : Tendsto (fun p : Σ i, X i => p.1) (outerLimit L P) L := fun s hs => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with i hi
  have h : {x : X i | (⟨i,x⟩ : Σ i, X i) ∉ (fun p : Σ i, X i => p.1) ⁻¹' s} = ∅ := eq_empty_of_forall_notMem fun x hx => hx hi
  exact ((congrArg _ h).trans measure_empty).symm

/-- A function converges in outer probability if, for each `ε`, it converges on a set whose complement eventually has outer probability at most `ε`. -/
theorem tendsto_of_tight {T : Type*} {k : Filter T} {f : (Σ i, X i) → T}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (Σ i, X i), (∀ᶠ i in L, P i {x | (⟨i,x⟩ : Σ i, X i) ∉ S} ≤ ε) ∧ Tendsto f (outerLimit L P ⊓ 𝓟 S) k) :
    Tendsto f (outerLimit L P) k := fun U hU => by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨S,hS,hf⟩ := h (ε/2) (ENNReal.half_pos hε.ne')
  have h₁ := mem_inf_principal.mp (hf hU)
  have h₂ : Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, X i) ∉ {p | p ∈ S → p ∈ f ⁻¹' U}}) L (𝓝 0) := h₁
  filter_upwards [hS,h₂.eventually_le_const (ENNReal.half_pos hε.ne')] with i h₃ h₄
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans ((add_le_add h₃ h₄).trans_eq (ENNReal.add_halves ε)))
  by_cases hs : (⟨i,x⟩ : Σ i, X i) ∈ S
  · exact Or.inr fun h => hx (h hs)
  · exact Or.inl hs

/-- Sets whose sections have uniformly small probabilities, for almost every value of the first variable, are negligible under an independent product. -/
theorem eventually_notMem_of_sections {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    {R : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (R i)]
    [∀ i, SFinite (P i)] {N : ∀ i, Set (E i × X i)} (hN : ∀ i, MeasurableSet (N i)) {r : I → ℝ≥0∞} (hr : Tendsto r L (𝓝 0))
    (h : ∀ᶠ i in L, ∀ᵐ e ∂R i, P i {x | (e,x) ∈ N i} ≤ r i) : ∀ᶠ p in outerLimit L (fun i => (R i).prod (P i)), p.2 ∉ N p.1 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with i hi
  refine (measure_mono (t := N i) fun w hw => not_not.mp hw).trans ?_
  rw [Measure.prod_apply (hN i)]
  exact (lintegral_mono_ae hi).trans_eq (by simp)

end NonparametricBayes.OuterMaps
