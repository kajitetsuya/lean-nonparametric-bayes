/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Convergence in outer probability for varying experiments
GV (2017), Definition 6.1, pp. 123–124. A filter on dependent observations
lets deterministic continuity and neighborhood arguments apply unchanged.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]

/-- A set of indexed observations is eventually true when its complement
has vanishing outer probability. No coupling of the experiments is used. -/
def outerLimit (L : Filter I) (P : ∀ i, Measure (X i)) : Filter (Σ i, X i) where
  sets := {s | Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, X i) ∉ s}) L (𝓝 0)}
  univ_sets := by simp; exact tendsto_const_nhds
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => bot_le) (.of_forall fun i => measure_mono fun _ hx h => hx (hst h))
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, X i) ∉ s}) L (𝓝 0) at hs
    change Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, X i) ∉ t}) L (𝓝 0) at ht
    have h := hs.add ht
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => bot_le) (.of_forall fun i => ?_)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    simp only [mem_ofPred_eq,mem_inter_iff,mem_union] at hx ⊢
    tauto

theorem tendsto_outerLimit_iff {Y : Type*} [TopologicalSpace Y]
    {L : Filter I} {P : ∀ i, Measure (X i)} {f : (Σ i, X i) → Y} {y : Y} :
    Tendsto f (outerLimit L P) (𝓝 y) ↔
      ∀ U ∈ 𝓝 y, Tendsto (fun i => P i {x | f ⟨i,x⟩ ∉ U}) L (𝓝 0) := by
  rfl

theorem outerLimit_zero_iff {L : Filter I} {P : ∀ i, Measure (X i)}
    {f : (Σ i, X i) → ℝ≥0∞} :
    Tendsto f (outerLimit L P) (𝓝 0) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i => P i {x | ε ≤ f ⟨i,x⟩}) L (𝓝 0) := by
  constructor
  · intro h ε hε
    simpa only [mem_Iio,not_lt] using (tendsto_outerLimit_iff.mp h (Iio ε) (gt_mem_nhds hε))
  intro h
  refine tendsto_order.2 ⟨fun ε hε => (not_lt_of_ge bot_le hε).elim,?_⟩
  intro ε hε
  change Tendsto (fun i => P i {x | ¬ f ⟨i,x⟩ < ε}) L (𝓝 0)
  simpa only [not_lt] using h ε hε

/-- Convergence is preserved under changes on asymptotically negligible
events, which need not be measurable. -/
theorem outerLimit_congr {L : Filter I} {P : ∀ i, Measure (X i)}
    {Y : Type*} {f g : (Σ i, X i) → Y} (h : Tendsto
      (fun i => P i {x | f ⟨i,x⟩ ≠ g ⟨i,x⟩}) L (𝓝 0)) :
    f =ᶠ[outerLimit L P] g := h

end NonparametricBayes
