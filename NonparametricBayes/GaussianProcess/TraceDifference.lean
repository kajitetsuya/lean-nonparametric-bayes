/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.MixedPowers

/-! # An exchangeable-pair trace inequality for arbitrary odd powers
Rosa, arXiv:2512.20503v1, Theorem 2, PDF p. 12. Deterministic trace form, suitable for
resampling individual independent observations.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}

theorem trace_difference_le (ha : A.IsHermitian) (hb : B.IsHermitian) (k : ℕ) :
    trace ((A-B) * (A^(2*k+1)-B^(2*k+1))) ≤
      (↑(2*k+1:ℕ):ℝ) * trace ((A-B)^2 * (A^(2*k)+B^(2*k))) := by
  obtain ⟨U,hu,h₁⟩ := exists_resolve ha
  obtain ⟨V,hv,h₂⟩ := exists_resolve hb
  let C := A-B
  have hc : Cᵀ = C := by
    simpa [Matrix.IsHermitian,C] using ha.sub hb
  have h (T : Matrix ι ι ℝ) :
      trace (C*T) = ∑ i, ∑ j, mixed U V C i j * mixed U V T i j := by
    simpa only [hc] using trace_transpose_mul_eq_sum hu.1 hv.1 C T
  have ht : trace (C^2*(A^(2*k)+B^(2*k))) =
      trace (C*(C*A^(2*k)+B^(2*k)*C)) := by
    rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,sq,Matrix.mul_assoc C C,
      Matrix.mul_assoc C C,← Matrix.mul_assoc C (B^(2*k)),trace_mul_comm (C * B^(2*k))]
  rw [ht,h,h,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mixed_odd_le (hu.pow_mul_eq_diagonal_pow h₁)
      (hv.transpose_mul_pow_eq_diagonal h₂) k i j

end NonparametricBayes.EmpiricalGram
