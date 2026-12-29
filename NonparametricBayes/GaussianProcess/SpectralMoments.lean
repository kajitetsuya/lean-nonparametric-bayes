/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GramSquares

/-! # Absorbing lower trace moments at a free scale
Rosa, arXiv:2512.20503v1, Theorem 2, p. 12. Use a scalar scale t for both the odd and
even traces before integration. This avoids dividing by a random
norm and handles zero directions.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

theorem le_powers (x : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t*x^(2*k+1) ≤ t^(2*k+2)+x^(2*k+2) ∧
    t^2*x^(2*k) ≤ t^(2*k+2)+x^(2*k+2) := by
  have hx := even_nonneg x k
  have hy : 0 ≤ x^(2*k+2) := by rw [pow_add];positivity
  rcases le_total |x| t with h|h
  · have he := (abs_even_eq x k).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) h (2*k))
    have hu := (le_abs_self x).trans h
    rw [pow_succ,pow_add t]
    have hv := mul_le_mul_of_nonneg_left he (sq_nonneg t)
    constructor <;> linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg ht.le hx)]
  have hw := pow_le_pow_left₀ ht.le h 2
  rw [sq_abs] at hw
  have he : t*x ≤ x^2 := by nlinarith [sq_nonneg (x-t)]
  rw [pow_succ,pow_add x]
  constructor <;> linarith [mul_le_mul_of_nonneg_left he hx,mul_le_mul_of_nonneg_left hw hx,
    show 0 ≤ t^(2*k+2) by positivity]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι ℝ}

theorem trace_pow_eq_sum (hy : Y.IsHermitian) (k : ℕ) :
    trace (Y^k) = ∑ i, hy.eigenvalues i ^ k := by
  obtain ⟨U,hu,he⟩ := exists_resolve hy
  rw [hu.2 k,trace_mul_cycle,he,Matrix.one_mul,trace_diagonal]

theorem even_trace_sum_nonneg (hy : Y.IsHermitian) (k : ℕ) :
    0 ≤ trace (Y^(2*k)) := by
  rw [trace_pow_eq_sum hy]
  exact Finset.sum_nonneg fun _ _ => even_nonneg _ _

theorem moment_bounds (hy : Y.IsHermitian) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    let M := (Fintype.card ι:ℝ)*t^(2*k+2) + trace (Y^(2*k+2))
    t*trace (Y^(2*k+1)) ≤ M ∧ t^2*trace (Y^(2*k)) ≤ M := by
  intro M
  have he : M = ∑ i, (t^(2*k+2)+hy.eigenvalues i^(2*k+2)) := by
    unfold M
    rw [trace_pow_eq_sum hy,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [he,trace_pow_eq_sum hy,trace_pow_eq_sum hy,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => (le_powers _ ht k).1,
    Finset.sum_le_sum fun _ _ => (le_powers _ ht k).2⟩

end NonparametricBayes.EmpiricalGram
