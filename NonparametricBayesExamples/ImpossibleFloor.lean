/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ThickGeometry

/-! # The shape cap in the printed prior mass bound
GV (2017), Lemma G.13, p. 568. If M may be smaller than one, the stated
inequality M k ε ≤ 1 need not allow the demanded minimum coordinate.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes.Examples

/-- Four cells, shapes 1/20, total 1/5, M=1/4, ε=4/5, A=1/16, and b=1.
The uniform target belongs to the simplex, but every coordinate would
have to exceed 8/25. -/
theorem impossible_floor :
    ∃ (a : Fin 4 → ℝ≥0) (x : Fin 4 → ℝ) (ε A M m : ℝ),
      ε ∈ Ioo 0 1 ∧ 0 < A ∧ 0 < m ∧ m ≤ M ∧
      (∀ i, A * ε ^ (1 : ℝ) ≤ a i ∧ (a i : ℝ) ≤ M) ∧
      M * Fintype.card (Fin 4) * ε ≤ 1 ∧ (∑ i, (a i : ℝ)) = m ∧
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ dirichletLaw a (thickRegion x ε (ε^2)) = 0 := by
  refine ⟨fun _ => 1/20, fun _ => 1/4, 4/5, 1/16, 1/4, 1/5, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, measure_dirichletLaw_thickRegion_eq_zero ⟨0, by norm_num⟩ _ ?_⟩ <;>
    norm_num [mem_Ioo]

end NonparametricBayes.Examples
