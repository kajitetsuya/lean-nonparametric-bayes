/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.EvidenceSearch

/-! # Measurable selection on a finite evidence search
Rousseau and Szabó, arXiv:1609.05067v4, Equation (16), PDF p. 13. Any finite family of measurable scores admits a measurable maximizer. Ties are permitted, including ties at infinity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {Y : Type*} [MeasurableSpace Y]

theorem exists_winner (s : ℕ → Y → ℝ≥0∞) (hs : ∀ i, Measurable (s i))
    (S : Finset ℕ) (hne : S.Nonempty) :
    ∃ f : Y → ℕ, Measurable f ∧ ∀ y, f y ∈ S ∧ ∀ i ∈ S, s i y ≤ s (f y) y := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S _ ih =>
    by_cases ht : S.Nonempty
    · obtain ⟨f,hf,hm⟩ := ih ht
      have hu : Measurable (fun y => s (f y) y) := by
        intro V hV
        have he : (fun y => s (f y) y) ⁻¹' V =
            ⋃ i : ℕ, (f ⁻¹' {i}) ∩ (s i ⁻¹' V) := by
          ext y
          simp
        rw [he]
        exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton _)).inter (hs i hV)
      let E := {y | s (f y) y ≤ s a y}
      have he : MeasurableSet E := measurableSet_le hu (hs a)
      refine ⟨E.piecewise (fun _ => a) f,measurable_const.piecewise he hf,fun y => ?_⟩
      obtain ⟨h₀,h₁⟩ := hm y
      by_cases h : y ∈ E
      · rw [Set.piecewise_eq_of_mem _ _ _ h]
        refine ⟨Finset.mem_insert_self _ _,fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        exact (h₁ i hi).trans h
      rw [Set.piecewise_eq_of_notMem _ _ _ h]
      refine ⟨Finset.mem_insert_of_mem h₀,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact le_of_not_ge h
      exact h₁ i hi
    rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    exact ⟨fun _ => a,measurable_const,by simp⟩

theorem exists_evidence_choice {X : Type*} [MeasurableSpace X] (ρ : ℕ → Measure X)
    [∀ j, IsProbabilityMeasure (ρ j)] {w : ℕ → Y → X → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (S : Finset ℕ) (hne : S.Nonempty) :
    ∃ f : Y → ℕ, Measurable f ∧ ∀ y, best ρ w S y (f y) :=
  exists_winner (fun j => evidence (ρ j) (w j)) (fun j => (hw j).lintegral_prod_right) S hne

end NonparametricBayes.SieveCoverage
