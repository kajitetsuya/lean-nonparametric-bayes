/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.KnotRecursion

/-! # Reproduction of shifted powers
GV (2017), §E.2 and Lemma E.5, pp. 550–552.
Marsden's identity is obtained here by canceling the two
endpoint factors at one step of the recursion.
-/
@[expose] public section
noncomputable section
open Set Finset
namespace NonparametricBayes

def knotProduct (K r : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ range r, (t-gridKnot K (i-j))

theorem knotProduct_left_eq (K r : ℕ) (t : ℝ) (i : ℕ) :
    knotProduct K (r+1) t i = knotProduct K r t i*(t-gridKnot K (i-r)) :=
  prod_range_succ _ _

theorem knotProduct_right_eq (K r : ℕ) (t : ℝ) (i : ℕ) :
    knotProduct K (r+1) t (i+1) = knotProduct K r t i*(t-gridKnot K (i+1)) := by
  rw [knotProduct,prod_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero,knotProduct]

theorem splineValue_eq_sub_pow {K : ℕ} (r : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) K) (t : ℝ) :
    splineValue K r x (knotProduct K r t) = (t-x)^r := by
  induction r with
  | zero => simp [splineValue,knotProduct]
  | succ r ih =>
    rw [splineValue]
    refine (splineValue_congr K r x (v := fun i => (t-x)*knotProduct K r t i) ?_).trans ?_
    · intro i hi hj
      obtain ⟨hl,hr⟩ := gridKnot_le_and_lt_gridKnot hx hi hj
      rw [knotBlend,knotProduct_right_eq,knotProduct_left_eq,
          div_eq_iff (sub_pos.mpr (hl.trans_lt hr)).ne']
      ring
    rw [splineValue_mul,ih,pow_succ']

theorem splineValue_sum {I : Type*} (s : Finset I) (K r : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) K)
    (u : I → ℕ → ℝ) :
    splineValue K r x (fun i => ∑ j ∈ s, u j i) = ∑ j ∈ s, splineValue K r x (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using splineValue_const r hx 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [splineValue_add,ih]

def knotBasis (K r : ℕ) (i : Fin (K+r)) (x : ℝ) : ℝ :=
  splineValue K r x (fun j => if i.val = j then 1 else 0)

theorem splineValue_eq_sum (K r : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) K) (u : ℕ → ℝ) :
    splineValue K r x u = ∑ i : Fin (K+r), u i.val*knotBasis K r i x := by
  have h (j : ℕ) (hj : ⌊x⌋₊ ≤ j) (hj' : j ≤ ⌊x⌋₊+r) :
      u j = ∑ i : Fin (K+r), u i.val*(if i.val = j then 1 else 0) := by
    have hk := (Nat.floor_lt hx.1).mpr hx.2
    rw [sum_eq_single_of_mem (⟨j,by omega⟩ : Fin (K+r)) (mem_univ _)]
    · simp
    intro i _ hi
    have he : i.val ≠ j := fun h => hi (Fin.ext h)
    simp [he]
  refine (splineValue_congr K r x h).trans ?_
  rw [splineValue_sum univ K r hx (fun (i : Fin (K+r)) j => u i.val*(if i.val = j then 1 else 0))]
  exact sum_congr rfl fun i _ => splineValue_mul K r x (u i.val) _

end NonparametricBayes
