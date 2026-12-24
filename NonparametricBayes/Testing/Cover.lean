/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Testing

/-!
# Tests for covered alternatives

GV (2017), (8.2), pp. 196–197 and Appendix D, pp. 538–539.
Covers can have arbitrary cells. A local test is needed at a point of the
alternative only when that cell actually meets it.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal

namespace NonparametricBayes

variable {X Θ I : Type*} [MeasurableSpace X]

/-- A local randomized test with uniform control of rejection and miss probabilities. -/
def Testable (P : Measure X) (Q : Θ → Measure X) (A : Set Θ) (α β : ℝ≥0∞) : Prop :=
  ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧ (∫⁻ x, φ x ∂P) ≤ α ∧
    ∀ θ ∈ A, (∫⁻ x, 1 - φ x ∂Q θ) ≤ β

/-- Aggregate a finite cover with a separate rejection budget for each cell.
The clipped sum is a randomized test, even for overlapping cells. -/
theorem testable_of_cover [Fintype I] {P : Measure X} {Q : Θ → Measure X}
    {A : Set Θ} (U : I → Set Θ) (cover : ∀ θ ∈ A, ∃ i, θ ∈ U i)
    (α : I → ℝ≥0∞) {β : ℝ≥0∞} (localTest : ∀ i, Testable P Q (A ∩ U i) (α i) β) :
    Testable P Q A (∑ i, α i) β := by
  classical
  unfold Testable at localTest
  choose φ hm hb hsize hmiss using localTest
  let ψ : X → ℝ≥0∞ := fun x => min 1 (∑ i, φ i x)
  have hsum : Measurable (fun x => ∑ i, φ i x) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  refine ⟨ψ, measurable_const.min hsum, fun x => min_le_left _ _, ?_, ?_⟩
  · calc
      _ ≤ ∫⁻ x, ∑ i, φ i x ∂P := lintegral_mono fun _ => min_le_right _ _
      _ = _ := lintegral_finsetSum _ (fun i _ => hm i)
      _ ≤ _ := Finset.sum_le_sum fun i _ => hsize i
  · intro θ hθ
    obtain ⟨i, hi⟩ := cover θ hθ
    refine le_trans (lintegral_mono ?_) (hmiss i θ ⟨hθ, hi⟩)
    intro x
    exact tsub_le_tsub_left (le_min (hb i x)
      (Finset.single_le_sum (f := fun j => φ j x) (fun _ _ => bot_le) (Finset.mem_univ i))) 1

/-- Recenter on a member of the alternative within each occupied cell. No need for
the original centers to lie in the model. This avoids the center issue in GV D.5. -/
theorem testable_of_diameter [Fintype I] {P : Measure X} {Q : Θ → Measure X}
    {A : Set Θ} (U : I → Set Θ) (cover : ∀ θ ∈ A, ∃ i, θ ∈ U i)
    (B : Θ → Set Θ) (small : ∀ i, ∀ θ ∈ A ∩ U i, A ∩ U i ⊆ B θ)
    {α β : ℝ≥0∞} (tests : ∀ θ ∈ A, Testable P Q (B θ) α β) :
    Testable P Q A (Fintype.card I * α) β := by
  suffices Testable P Q A (∑ _i : I, α) β by simpa using this
  refine testable_of_cover U cover (fun _ => α) fun i => ?_
  by_cases h : (A ∩ U i).Nonempty
  · obtain ⟨θ, hθ⟩ := h
    obtain ⟨φ, hm, hb, hsize, hmiss⟩ := tests θ hθ.1
    exact ⟨φ, hm, hb, hsize, fun η hη => hmiss η (small i θ hθ hη)⟩
  exact ⟨fun _ => 0, measurable_const, fun _ => bot_le, by simp,
    fun θ hθ => (h ⟨θ, hθ⟩).elim⟩

/-- Finite-cover tests in the loss geometry, allowing a distinct pseudometric for
the balls. The triangle estimate is only needed inside each cell. GV (8.2), p. 196. -/
theorem testable_of_net [Fintype I] {P : Measure X} {Q : Θ → Measure X}
    {A : Set Θ} (e : Θ → Θ → ℝ) (centers : I → Θ) (r : ℝ)
    (cover : ∀ θ ∈ A, ∃ i, e θ (centers i) < r)
    (tri : ∀ θ ∈ A, ∀ η ∈ A, ∀ i, e η θ ≤ e η (centers i) + e θ (centers i))
    {α β : ℝ≥0∞} (tests : ∀ θ ∈ A, Testable P Q {η | e η θ < r + r} α β) :
    Testable P Q A (Fintype.card I * α) β := by
  refine testable_of_diameter (fun i => {θ | e θ (centers i) < r}) cover
    (fun θ => {η | e η θ < r + r}) ?_ tests
  intro i θ hθ η hη
  exact lt_of_le_of_lt (tri θ hθ.1 η hη.1 i) (add_lt_add hη.2 hθ.2)

end NonparametricBayes
