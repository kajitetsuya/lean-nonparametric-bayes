/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CellFunctional

/-! # Dual functions on the full knot sequence
GV (2017), Appendix E.2, Lemma E.6, pp. 552–553. Assign each
index to a single active cell. A cell receives at most r+1
indices, including the final cell at the clamped boundary.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes
variable {K r : ℕ} [NeZero K] {C : ℝ} {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ}

def selectedCell (K r : ℕ) [NeZero K] (j : Fin (K+r)) : Fin K :=
  ⟨min j.val (K-1),by have := NeZero.pos K; omega⟩

def selectedOffset (K r : ℕ) [NeZero K] (j : Fin (K+r)) : Fin (r+1) :=
  ⟨j.val-(selectedCell K r j).val,by unfold selectedCell; simp only; omega⟩

theorem activeIndex_eq (K r : ℕ) [NeZero K] (j : Fin (K+r)) :
    activeIndex (selectedCell K r j) (selectedOffset K r j) = j :=
  Fin.ext (Nat.add_sub_of_le (min_le_left _ _))

def splineDual (K r : ℕ) [NeZero K] (g : (Fin r → Fin (2*r+1)) → ℝ → ℝ)
    (j : Fin (K+r)) : ℝ → ℝ :=
  cellLift (selectedCell K r j) (g (knotPattern (selectedCell K r j) (selectedOffset K r j)))

theorem IsCellDualTable.dualBasis_unitBase (h : IsCellDualTable r g C) (K : ℕ) [NeZero K] :
    DualBasis unitBase (splineBasis K r) (splineDual K r g) := by
  intro i j
  have he := h.integral_unitBase_eq (selectedCell K r i) (selectedOffset K r i) j
  rw [activeIndex_eq] at he
  by_cases hij : i = j <;> simpa only [splineDual,hij,ite_true,ite_false] using he

theorem mem_range_activeIndex {x : ℝ} {m : Fin K}
    (hm : ∀ l, x ∈ gridBin l → l = m) {j : Fin (K+r)}
    (hj : splineDual K r g j x ≠ 0) : j ∈ Set.range (activeIndex (r := r) m) := by
  have he := hm _ (cellLift_mem hj)
  exact ⟨selectedOffset K r j,by rw [← he];exact activeIndex_eq K r j⟩

theorem IsCellDualTable.localizedFamily_unitBase (h : IsCellDualTable r g C) (hc : 0 ≤ C)
    (K : ℕ) [NeZero K] :
    LocalizedFamily unitBase (splineDual K r g) ((r+1:ℝ)*(K*C)) C := by
  refine ⟨fun _ => cellLift_measurable _ (h.1 _).measurable,?_,
    fun j => h.integral_unitBase_le (selectedCell K r j) (selectedOffset K r j)⟩
  filter_upwards [(balancedCells_unitBase K).2.1] with x hx
  obtain ⟨m,_,hm⟩ := hx
  let f := fun i => |splineDual K r g i x|
  have he : (∑ i, f (activeIndex m i)) = ∑ j, f j := by
    refine Fintype.sum_of_injective (activeIndex m) (activeIndex_injective m) _ _ ?_ (fun _ => rfl)
    intro j hj
    exact abs_eq_zero.mpr (by by_contra hn; exact hj (mem_range_activeIndex hm hn))
  refine he.symm.trans_le ?_
  calc
    _ ≤ ∑ _i : Fin (r+1), (K:ℝ)*C := Finset.sum_le_sum fun i _ =>
      abs_cellLift_le (selectedCell K r (activeIndex m i)) hc (h.2.1 _) x
    _ = _ := by simp

end NonparametricBayes
