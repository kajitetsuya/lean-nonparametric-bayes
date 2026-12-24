/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BarrierWalk

/-! # Free walk counts and the central binomial ratio
GV (2017), Corollary 12.4, p. 365. Symmetry and finite speed follow from the
kernel recursion. Pascal's identity gives counts even when the
barrier lies beyond the range of all bridges.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

theorem free_symm (n : ℕ) (z : ℤ) : free n (-z) = free n z := by
  induction n generalizing z with
  | zero => simp [free_zero]
  | succ n ih =>
    rw [free_step,free_step,show -z+1 = -(z-1) by omega,show -z-1 = -(z+1) by omega,
      ih,ih,add_comm]

theorem free_vanish (n : ℕ) (z : ℤ) (hz : (n:ℤ) < z ∨ z < -(n:ℤ)) : free n z = 0 := by
  induction n generalizing z with
  | zero => rw [free_zero,ite_eq_right (by omega)]
  | succ n ih => rw [free_step,ih _ (by omega),ih _ (by omega),zero_add]

theorem free_choose (n k : ℕ) : free n ((n:ℤ)-2*k) = (n.choose k:ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [free_zero]
    | succ k => rw [free_zero,ite_eq_right (by omega)];simp
  | succ n ih =>
    rw [free_step]
    cases k with
    | zero =>
      rw [free_vanish _ _ (by omega),
        show ((↑(n+1:ℕ):ℤ)-2*(0:ℕ))-1 = (n:ℤ)-2*(0:ℕ) by omega,ih]
      simp
    | succ k =>
      rw [show ((↑(n+1:ℕ):ℤ)-2*(k+1:ℕ))+1 = (n:ℤ)-2*k by omega,
        show ((↑(n+1:ℕ):ℤ)-2*(k+1:ℕ))-1 = (n:ℤ)-2*(k+1:ℕ) by omega,ih,ih,
        Nat.choose_succ_succ,Nat.cast_add]

theorem free_even (m j : ℕ) : free (2*m) (2*(j:ℤ)) = ((2*m).choose (m+j):ℝ) := by
  rw [← free_symm,show -(2*(j:ℤ)) = ↑(2*m:ℕ)-2*↑(m+j:ℕ) by omega,free_choose]

theorem central (m : ℕ) : free (2*m) 0 = ((2*m).choose m:ℝ) := by
  simpa using free_even m 0

theorem central_pos (m : ℕ) : 0 < free (2*m) 0 := by
  rw [central]
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

def ratio (m j : ℕ) := ((2*m).choose (m+j):ℝ) / ((2*m).choose m:ℝ)

theorem ratio_zero (m : ℕ) : ratio m 0 = 1 := by
  have hp := central_pos m
  rw [central] at hp
  rw [ratio,add_zero,div_self hp.ne']

theorem ratio_nonneg (m j : ℕ) : 0 ≤ ratio m j := by unfold ratio;positivity

theorem ratio_outside {m j : ℕ} (h : m < j) : ratio m j = 0 := by
  rw [ratio,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_div]

end NonparametricBayes.SignWalk
