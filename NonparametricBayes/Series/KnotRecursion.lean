/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Clamped splines by corner cutting
GV (2017), §E.2, pp. 550–551. In knot units, the K cells are
[0,1), …, [K−1,K). Degree r means order r+1. The evaluator
uses a natural coefficient sequence, of which only K+r entries
can affect values inside the interval.
-/
@[expose] public section
noncomputable section
open Set Finset
namespace NonparametricBayes

def gridKnot (K i : ℕ) : ℝ := min (i:ℝ) (K:ℝ)

def knotBlend (K r : ℕ) (x : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((gridKnot K (i+1)-x)*u i + (x-gridKnot K (i-r))*u (i+1)) /
    (gridKnot K (i+1)-gridKnot K (i-r))

def splineValue (K : ℕ) : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, x, u => u ⌊x⌋₊
  | r+1, x, u => splineValue K r x (knotBlend K r x u)

variable {K r i : ℕ} {x : ℝ}

theorem gridKnot_le_and_lt_gridKnot (hx : x ∈ Ico (0:ℝ) K) (hi : ⌊x⌋₊ ≤ i) (hj : i ≤ ⌊x⌋₊+r) :
    gridKnot K (i-r) ≤ x ∧ x < gridKnot K (i+1) := by
  refine ⟨(min_le_left _ _).trans ((Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr hj)).trans
    (Nat.floor_le hx.1)),lt_min ?_ hx.2⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one x).trans_le (by gcongr)

theorem splineValue_congr (K r : ℕ) (x : ℝ) {u v : ℕ → ℝ}
    (h : ∀ i, ⌊x⌋₊ ≤ i → i ≤ ⌊x⌋₊+r → u i = v i) :
    splineValue K r x u = splineValue K r x v := by
  induction r generalizing u v with
  | zero => exact h _ le_rfl le_rfl
  | succ r ih =>
    rw [splineValue,splineValue]
    apply ih
    intro i hi hj
    rw [knotBlend,knotBlend,h i hi (by omega),h (i+1) (by omega) (by omega)]

theorem splineValue_mono (r : ℕ) (hx : x ∈ Ico (0:ℝ) K) {u v : ℕ → ℝ}
    (h : ∀ i, ⌊x⌋₊ ≤ i → i ≤ ⌊x⌋₊+r → u i ≤ v i) :
    splineValue K r x u ≤ splineValue K r x v := by
  induction r generalizing u v with
  | zero => exact h _ le_rfl le_rfl
  | succ r ih =>
    rw [splineValue,splineValue]
    apply ih
    intro i hi hj
    obtain ⟨hl,hr⟩ := gridKnot_le_and_lt_gridKnot hx hi hj
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h i hi (by omega)) (sub_nonneg.mpr hr.le))
        (mul_le_mul_of_nonneg_left (h (i+1) (by omega) (by omega)) (sub_nonneg.mpr hl)))
      (sub_nonneg.mpr (hl.trans hr.le))

theorem splineValue_const (r : ℕ) (hx : x ∈ Ico (0:ℝ) K) (c : ℝ) :
    splineValue K r x (fun _ => c) = c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [splineValue]
    refine (splineValue_congr K r x (v := fun _ => c) ?_).trans ih
    intro i hi hj
    obtain ⟨hl,hr⟩ := gridKnot_le_and_lt_gridKnot hx hi hj
    rw [knotBlend,div_eq_iff (sub_pos.mpr (hl.trans_lt hr)).ne']
    ring

theorem splineValue_add (K r : ℕ) (x : ℝ) (u v : ℕ → ℝ) :
    splineValue K r x (fun i => u i+v i) = splineValue K r x u+splineValue K r x v := by
  induction r generalizing u v with
  | zero => rfl
  | succ r ih =>
    rw [splineValue,splineValue,splineValue,← ih]
    apply splineValue_congr
    intro i _ _
    unfold knotBlend
    ring

theorem splineValue_mul (K r : ℕ) (x a : ℝ) (u : ℕ → ℝ) :
    splineValue K r x (fun i => a*u i) = a*splineValue K r x u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [splineValue,splineValue,← ih]
    apply splineValue_congr
    intro i _ _
    unfold knotBlend
    ring

end NonparametricBayes
