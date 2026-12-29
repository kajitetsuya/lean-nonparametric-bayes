/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Cover

/-! # Countable testing with nonuniform errors
GV (2017), Lemma D.3 and Theorem D.5, pp. 537–539.
One measurable test controls every cell simultaneously. Neither the cells
nor their membership relation need be measurable for this assertion.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ I : Type*} [MeasurableSpace X] [Countable I]
    {P : Measure X} {Q : Θ → Measure X} {U : I → Set Θ} {α β : I → ℝ≥0∞}

/-- The supremum of the local tests retains each of the individual
miss bounds. Overlap of cells may improve the bound. -/
theorem exists_simultaneous_tests (h : ∀ i, Testable P Q (U i) (α i) (β i)) :
    ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧
      (∫⁻ x, φ x ∂P) ≤ ∑' i, α i ∧
      ∀ i, ∀ θ ∈ U i, (∫⁻ x, 1 - φ x ∂Q θ) ≤ β i := by
  unfold Testable at h
  choose ψ hm hb ha ht using h
  let φ := fun x => ⨆ i, ψ i x
  refine ⟨φ, Measurable.iSup hm, fun x => iSup_le (fun i => hb i x), ?_, ?_⟩
  · calc
      _ ≤ ∫⁻ x, ∑' i, ψ i x ∂P := lintegral_mono fun x =>
        iSup_le fun i => le_tsum (f := fun j => ψ j x) i
      _ = ∑' i, ∫⁻ x, ψ i x ∂P := lintegral_tsum (fun i => (hm i).aemeasurable)
      _ ≤ _ := tsum_le_tsum ha
  · intro i θ hθ
    exact (lintegral_mono (fun x => tsub_le_tsub_left
      (show ψ i x ≤ φ x from le_iSup (fun j => ψ j x) i) 1)).trans (ht i θ hθ)

/-- Aggregate miss costs using the actual prior masses and an arbitrary
residual event. No partition, disjointness, or common miss budget is needed. -/
theorem integrated_cover_miss_le [MeasurableSpace Θ] {π : Measure Θ} {A B : Set Θ}
    {f : Θ → ℝ≥0∞} (hc : A ⊆ B ∪ ⋃ i, U i) (hB : MeasurableSet B)
    (hU : ∀ i, MeasurableSet (U i)) (hb : ∀ θ ∈ B, f θ ≤ 1)
    (hu : ∀ i, ∀ θ ∈ U i, f θ ≤ β i) :
    (∫⁻ θ in A, f θ ∂π) ≤ π B + ∑' i, β i * π (U i) := by
  calc
    _ ≤ ∫⁻ θ in B ∪ ⋃ i, U i, f θ ∂π := lintegral_mono_set hc
    _ ≤ (∫⁻ θ in B, f θ ∂π) + ∫⁻ θ in ⋃ i, U i, f θ ∂π := lintegral_union_le _ _ _
    _ ≤ _ := by
      refine add_le_add ?_ ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun i => ?_))
      · exact (setLIntegral_mono' hB hb).trans_eq (by simp)
      · rw [← setLIntegral_const]
        exact setLIntegral_mono' (hU i) (hu i)

end NonparametricBayes
