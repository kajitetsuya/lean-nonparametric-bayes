/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralPair

/-! # Odd powers in the two spectral bases
Rosa, arXiv:2512.20503v1, Theorem 2, p. 12. The identity does not require the matrices
to commute. The overlap is the change of basis matrix.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B U V : Matrix ι ι ℝ} {a b : ι → ℝ}

theorem Resolves.pow_mul_eq_diagonal_pow (h : Resolves U a A) (hu : Uᵀ * U = 1) (k : ℕ) :
    A^k * U = U * diagonal (fun i => a i^k) := by
  rw [h.2 k,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem Resolves.transpose_mul_pow_eq_diagonal (h : Resolves V b B) (hv : Vᵀ * V = 1) (k : ℕ) :
    Vᵀ * B^k = diagonal (fun i => b i^k) * Vᵀ := by
  rw [h.2 k,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]

theorem mixed_diff
    (hu : ∀ k : ℕ, A^k * U = U * diagonal (fun i => a i^k))
    (hv : ∀ k : ℕ, Vᵀ * B^k = diagonal (fun i => b i^k) * Vᵀ)
    (k : ℕ) (i j : ι) :
    mixed U V (A^k-B^k) i j = (a j^k-b i^k)*mixed U V 1 i j := by
  have h₁ := mixed_right_eq (V := V) hu 1 k i j
  have h₂ := mixed_eq (U := U) hv 1 k i j
  rw [Matrix.one_mul] at h₁
  rw [Matrix.mul_one] at h₂
  have he : mixed U V (A^k-B^k) = mixed U V (A^k)-mixed U V (B^k) := by
    unfold mixed;rw [Matrix.mul_sub,Matrix.sub_mul]
  rw [he,Matrix.sub_apply,h₁,h₂]
  ring

theorem mixed_odd_le
    (hu : ∀ k : ℕ, A^k * U = U * diagonal (fun i => a i^k))
    (hv : ∀ k : ℕ, Vᵀ * B^k = diagonal (fun i => b i^k) * Vᵀ)
    (k : ℕ) (i j : ι) :
    mixed U V (A-B) i j * mixed U V (A^(2*k+1)-B^(2*k+1)) i j ≤
      (↑(2*k+1:ℕ):ℝ) * (mixed U V (A-B) i j *
        mixed U V ((A-B)*A^(2*k)+B^(2*k)*(A-B)) i j) := by
  have h := mixed_diff hu hv 1 i j
  simp only [pow_one] at h
  have he (C D : Matrix ι ι ℝ) : mixed U V (C+D) = mixed U V C + mixed U V D := by
    unfold mixed;rw [Matrix.mul_add,Matrix.add_mul]
  rw [he,Matrix.add_apply,mixed_right_eq hu,mixed_eq hv,mixed_diff hu hv,h]
  exact (odd_difference_le (a j) (b i) (mixed U V 1 i j) k).trans_eq (by ring)

end NonparametricBayes.EmpiricalGram
