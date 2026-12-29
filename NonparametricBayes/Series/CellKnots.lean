/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineBasis

/-! # Active knots and local coordinates
GV (2017), Appendix E.2, properties (iii)–(iv), p. 551.
Subtracting the left endpoint leaves only finitely many possible
knot vectors for all mesh sizes, including boundary cells.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes

variable {K r : ℕ}

def activeIndex (m : Fin K) (i : Fin (r+1)) : Fin (K+r) :=
  ⟨m.val+i.val,by omega⟩

theorem activeIndex_injective (m : Fin K) :
    Function.Injective (activeIndex (r := r) m) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem in_knot_cell (m : Fin K) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    (m.val:ℝ)+y ∈ Ico (0:ℝ) K ∧ ⌊(m.val:ℝ)+y⌋₊ = m.val := by
  have hp := add_nonneg (Nat.cast_nonneg m.val) hy.1
  have hl := add_lt_add_right hy.2 (m.val:ℝ)
  have h : (m.val:ℝ)+1 ≤ K := by exact_mod_cast m.isLt
  exact ⟨⟨hp,hl.trans_le h⟩,(Nat.floor_eq_iff hp).mpr ⟨le_add_of_nonneg_right hy.1,hl⟩⟩

theorem mem_range_activeIndex_of_ne_zero (m : Fin K) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1)
    {j : Fin (K+r)} (h : knotBasis K r j (m.val+y) ≠ 0) :
    j ∈ Set.range (activeIndex (r := r) m) := by
  obtain ⟨hx,he⟩ := in_knot_cell m hy
  have hi := knotBasis_support hx h
  rw [he] at hi
  exact ⟨⟨j.val-m.val,by omega⟩,Fin.ext (Nat.add_sub_of_le hi.1)⟩

def cellSpline (r : ℕ) (m : Fin K) (i : Fin (r+1)) (y : ℝ) :=
  knotBasis K r (activeIndex m i) (m.val+y)

theorem cellSpline_power_eq (r : ℕ) (m : Fin K) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (t : ℝ) :
    (∑ i : Fin (r+1), knotProduct K r (m.val+t) (activeIndex m i).val*cellSpline r m i y)
      = (t-y)^r := by
  have hx := (in_knot_cell m hy).1
  refine (Fintype.sum_of_injective (activeIndex m) (activeIndex_injective m) _
    (fun j => knotProduct K r (m.val+t) j.val*knotBasis K r j (m.val+y)) ?_
    (fun _ => rfl)).trans ?_
  · intro j hj
    rw [show knotBasis K r j (m.val+y) = 0 from
      by by_contra h; exact hj (mem_range_activeIndex_of_ne_zero m hy h),mul_zero]
  rw [← splineValue_eq_sum K r hx,splineValue_eq_sub_pow r hx,add_sub_add_left_eq_sub]

def knotPattern (m : Fin K) (i : Fin (r+1)) (j : Fin r) : Fin (2*r+1) :=
  ⟨min (m.val+i.val-j.val) K + r - m.val,by omega⟩

def patternPower (a : Fin r → Fin (2*r+1)) (t : ℝ) :=
  ∏ j : Fin r, (t-((a j).val-(r:ℝ)))

theorem patternPower_eq_knotProduct (m : Fin K) (i : Fin (r+1)) (t : ℝ) :
    patternPower (knotPattern m i) t = knotProduct K r (m.val+t) (activeIndex m i).val := by
  unfold patternPower knotProduct
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold knotPattern gridKnot activeIndex
  have hm : m.val ≤ min (m.val+i.val-j.val) K + r := by omega
  simp only [Nat.cast_sub hm,Nat.cast_add,Nat.cast_min]
  ring

end NonparametricBayes
