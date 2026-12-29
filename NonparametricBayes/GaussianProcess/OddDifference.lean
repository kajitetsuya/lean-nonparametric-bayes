/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A scalar bound for the odd power trace inequality
Rosa, arXiv:2512.20503v1, Theorem 2, PDF p. 12. The trace moment argument will use
the bound after passage to two different spectral bases.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

theorem abs_even_eq (x : ℝ) (k : ℕ) : |x|^(2*k) = x^(2*k) := by
  rw [pow_mul,pow_mul,sq_abs]

theorem even_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x^(2*k) := by
  rw [← abs_even_eq];positivity

theorem odd_factor_le (x y : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (2*k+1), x^i * y^(2*k+1-1-i)) ≤
      (↑(2*k+1:ℕ):ℝ)*(x^(2*k)+y^(2*k)) := by
  let m := max |x| |y|
  have hu : m^(2*k) ≤ x^(2*k)+y^(2*k) := by
    unfold m
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h,abs_even_eq]
      exact le_add_of_nonneg_left (even_nonneg x k)
    rw [max_eq_left h,abs_even_eq]
    exact le_add_of_nonneg_right (even_nonneg y k)
  calc
    _ ≤ ∑ _i ∈ Finset.range (2*k+1), (x^(2*k)+y^(2*k)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he := Finset.mem_range.mp hi
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_pow,abs_pow]
      refine le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ |y|) i)
        (pow_le_pow_left₀ (abs_nonneg y) (le_max_right |x| _) _) (by positivity)
        (by positivity)) ?_
      rw [← pow_add,show i+(2*k+1-1-i) = 2*k by omega]
      exact hu
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem odd_difference_le (x y z : ℝ) (k : ℕ) :
    ((x-y)*z) * ((x^(2*k+1)-y^(2*k+1))*z) ≤
      (↑(2*k+1:ℕ):ℝ) * (((x-y)*z)^2 * (x^(2*k)+y^(2*k))) := by
  rw [← geom_sum₂_mul]
  linarith [mul_le_mul_of_nonneg_right (odd_factor_le x y k) (sq_nonneg ((x-y)*z))]

end NonparametricBayes.EmpiricalGram
