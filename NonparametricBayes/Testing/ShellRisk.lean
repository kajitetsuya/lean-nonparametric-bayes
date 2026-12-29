/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Recenter
public import NonparametricBayes.Testing.ShellTests

/-! # Entropy tests with two unrelated discrepancies
GV (2017), Theorem D.5, pp. 538–539. Use half the available testing
radius for external centers. The cover only needs to cover the shell,
and the test at a selected point only needs to work within that shell.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ Y : Type*} [MeasurableSpace X] {P : Measure X} {Q : Θ → Measure X}
    {S : Set Θ} {e : Θ → Θ → ℝ} {a b ρ : ℝ≥0∞}

/-- The cardinality cost is paid only on the first error. -/
theorem testable_of_external_net {A : Set Θ} {d : Y → Θ → ℝ} {r : ℝ}
    {N : ℕ} {C : Finset Y} (hn : C.card ≤ N) (h : StrictNet A d (r/2) C)
    (ht : ∀ y ∈ C, ∀ x ∈ A, ∀ z ∈ A, e x z ≤ d y x + d y z)
    (hl : ∀ x ∈ A, Testable P Q {z | z ∈ A ∧ e x z < r} a b) :
    Testable P Q A (N * a) b := by
  obtain ⟨F,hF,hc,hcard⟩ := h.exists_recenter (Subset.refl A) ht
  rw [add_halves] at hc
  obtain ⟨φ,hm,hb,ha,hβ⟩ := hc.testable hF hl
  exact ⟨φ,hm,hb,ha.trans (mul_le_mul' (Nat.cast_le.mpr (hcard.trans hn)) le_rfl),hβ⟩

/-- Corrected local entropy test. The index k starts at zero. For the
usual exponential rate use ρ = exp(−K ε²). The zero and unit cases
are included in the extended-valued bound. -/
theorem exists_shell_test_of_external {d : Θ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hr : ρ ≤ 1) (r : ℕ → ℝ) {N : ℕ} (t : Y → Θ → ℝ)
    (ht : ∀ y, ∀ x ∈ S, ∀ z ∈ S, e x z ≤ t y x + t y z)
    (hc : ∀ k, ∃ C : Finset Y, C.card ≤ N ∧ StrictNet (shell S d ε k) t (r k / 2) C)
    (hl : ∀ k, ∀ x ∈ shell S d ε k,
      Testable P Q {z | z ∈ shell S d ε k ∧ e x z < r k}
        (a * ρ^((k+1)^2)) (b * ρ^((k+1)^2))) :
    ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧
      (∫⁻ x, φ x ∂P) ≤ (N * a) * (ρ * (1-ρ)⁻¹) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ S, j*ε < d θ →
        (∫⁻ x, 1 - φ x ∂Q θ) ≤ b * ρ^(j^2) := by
  apply exists_shell_test he hr
  intro k
  obtain ⟨C,hN,hcov⟩ := hc k
  rw [mul_assoc]
  exact testable_of_external_net hN hcov
    (fun y _ x hx z hz => ht y x hx.1 z hz.1) (hl k)

/-- A common test works on countably many sets. The prior penalty for
each set is its own mass times its own miss probability. -/
theorem IsPosterior.risk_le_of_countable_cover [MeasurableSpace Θ]
    {π : Measure Θ} [IsFiniteMeasure π] {K : ProbabilityTheory.Kernel Θ X}
    [ProbabilityTheory.IsMarkovKernel K] {R : ProbabilityTheory.Kernel X Θ}
    [ProbabilityTheory.IsMarkovKernel R] (hR : IsPosterior π K R)
    {A B : Set Θ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {Z : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    {I : Type*} [Countable I] (U : I → Set Θ) (hU : ∀ i, MeasurableSet (U i))
    (hc : A ⊆ B ∪ ⋃ i, U i) {α β : I → ℝ≥0∞}
    (h : ∀ i, Testable P K (U i) (α i) (β i)) :
    (∫⁻ x, R x A ∂P) ≤ (∑' i, α i) + P {x | Z x < z} +
      z⁻¹ * (π B + ∑' i, β i * π (U i)) := by
  obtain ⟨φ,hm,hb,ha,hβ⟩ := exists_simultaneous_tests h
  refine (hR.risk_le hA hZ hl hm (measurable_const.sub hm)
    (fun x => (add_tsub_cancel_of_le (hb x)).ge) hz ht).trans ?_
  refine add_le_add (add_le_add ha le_rfl) (mul_le_mul' le_rfl ?_)
  apply integrated_cover_miss_le hc hB hU _ hβ
  intro θ _
  calc
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂K θ := lintegral_mono (fun _ => tsub_le_self)
    _ = 1 := by simp

end NonparametricBayes
