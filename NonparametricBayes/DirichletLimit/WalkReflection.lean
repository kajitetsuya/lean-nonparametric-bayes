/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.WalkImages

/-! # Exact finite bridge tails by reflection
GV (2017), Corollary 12.4, p. 365. Both hitting probabilities include equality
at the integer barrier. The terminal endpoint of every path
in the experiment is fixed at zero.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

theorem reflected {b z : ℤ} (hz : z ≤ b) (hb : 0 < b) (n : ℕ) :
    killed (Iio b) n z = free n z-free n (2*b-z) := by
  induction n generalizing z with
  | zero =>
    obtain he|he := hz.eq_or_lt
    · subst z
      rw [killed_outside (show b ∉ Iio b from lt_irrefl b),
        show 2*b-b = b by ring,sub_self]
    rw [killed_zero (show z ∈ Iio b from he),free_zero,free_zero,
      ite_eq_right (show 2*b-z ≠ 0 by omega),sub_zero]
  | succ n ih =>
    obtain he|he := hz.eq_or_lt
    · subst z
      rw [killed_outside (show b ∉ Iio b from lt_irrefl b),
        show 2*b-b = b by ring,sub_self]
    rw [killed_step (show z ∈ Iio b from he),free_step,free_step,
      ih (show z+1 ≤ b by omega),ih (show z-1 ≤ b by omega),
      show 2*b-(z+1) = 2*b-z-1 by omega,show 2*b-(z-1) = 2*b-z+1 by omega]
    ring

def hitRate (A : Set ℤ) (m : ℕ) := 1-killed A (2*m) 0 / free (2*m) 0

theorem one_reflection (m : ℕ) {b : ℕ} (hb : 0 < b) :
    hitRate (Iio (b:ℤ)) m = ratio m b := by
  have hp := central_pos m
  rw [hitRate,reflected (by omega) (by omega),sub_zero,free_even,sub_div,
    div_self hp.ne',sub_sub_cancel,central,ratio]

theorem two_reflection (m : ℕ) {b : ℕ} (hb : 0 < b) :
    hitRate (Ioo (-(b:ℤ)) b) m =
      2*∑ j ∈ Finset.range (2*m), (-1:ℝ)^j*ratio m ((j+1)*b) := by
  let F := free (2*m) 0
  have hp : 0 < F := central_pos m
  have he (j : ℕ) :
      (-1:ℝ)^(j+1)*(free (2*m) (0+shift b j)+free (2*m) (0-shift b j)) =
        -2*F*((-1:ℝ)^j*ratio m ((j+1)*b)) := by
    have h : shift b j = 2*↑((j+1)*b:ℕ) := by unfold shift;push_cast;ring
    rw [zero_add,zero_sub,free_symm,h,free_even,ratio,← central,pow_succ]
    change _ = -2*F*((-1:ℝ)^j*(_/F))
    field_simp
    ring
  rw [hitRate,killed_images (by omega) (le_refl _) (by constructor <;> omega),images]
  simp_rw [he]
  rw [← Finset.mul_sum]
  change 1-(F+ -2*F*_)/F = _
  field_simp
  ring

end NonparametricBayes.SignWalk
