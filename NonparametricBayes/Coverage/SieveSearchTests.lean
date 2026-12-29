/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchTests
public import NonparametricBayes.Testing.Recenter
public import NonparametricBayes.Testing.ShellTests

/-! # One search test from within-model covers
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A2(ii)–(iii), PDF pp. 8–9. Each label can have its own initial radius and exponential budget. The type I error pays once for each cover, and the exported type II bound is the uniform miss bound; the shell decay is not retained.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace Y] {P : Measure Y} {Q : X → Measure Y}

theorem testable_setOf_and_mem {S : Set X} {e : X → ℝ} {d : X → X → ℝ}
    {r : ℝ} (hr : 0 < r) (u : ℕ → ℝ)
    {b : ℝ≥0∞} (hb : b ≤ 1) (F : ℕ → Finset X)
    (hf : ∀ j, (↑(F j) : Set X) ⊆ shell S e r j)
    (hc : ∀ j, StrictNet (shell S e r j) d (u j) (F j))
    (hn : ∀ j, (F j).card * (b^((j+1)^2)) ≤ (1:ℝ≥0∞))
    (ht : ∀ j, ∀ x ∈ shell S e r j,
      Testable P Q {z | z ∈ shell S e r j ∧ d x z < u j}
        ((b^((j+1)^2))^2) ((b^((j+1)^2))^2)) :
    Testable P Q {x | x ∈ S ∧ r < e x} (b*(1-b)⁻¹) b := by
  have hh (j) : Testable P Q (shell S e r j)
      (1*b^((j+1)^2)) (1*b^((j+1)^2)) := by
    obtain ⟨φ,hm,hp,hu,hv⟩ := (hc j).testable (hf j) (ht j)
    refine ⟨φ,hm,hp,hu.trans ?_,fun x hx => (hv x hx).trans ?_⟩
    · rw [sq,← mul_assoc]
      exact mul_le_mul' (hn j) le_rfl
    rw [sq]
    exact mul_le_mul' (pow_le_one₀ bot_le hb) le_rfl
  obtain ⟨φ,hm,hp,hu,hv⟩ := exists_shell_test hr hb hh
  rw [one_mul] at hu
  refine ⟨φ,hm,hp,hu,fun x hx => ?_⟩
  simpa using hv 1 le_rfl x hx.1 (by simpa using hx.2)

theorem exists_search_test (S : Finset ℕ) (A : ℕ → Set X) (u v : ℕ → ℝ≥0∞)
    (h : ∀ i ∈ S, Testable P Q (A i) (u i) (v i)) :
    ∃ φ : Y → ℝ≥0∞, Measurable φ ∧ (∀ y, φ y ≤ 1) ∧
      (∫⁻ y, φ y ∂P) ≤ ∑ i ∈ S, u i ∧
      ∀ i ∈ S, ∀ x ∈ A i, (∫⁻ y, 1-φ y ∂Q x) ≤ v i := by
  obtain ⟨φ,hm,hp,hu,hv⟩ := exists_simultaneous_tests
    (U := fun i : ↥S => A i) (α := fun i => u i) (β := fun i => v i)
    (fun i => h i i.property)
  rw [tsum_fintype,Finset.univ_eq_attach,Finset.sum_attach S u] at hu
  exact ⟨φ,hm,hp,hu,fun i hi => hv ⟨i,hi⟩⟩

end NonparametricBayes.SieveCoverage
