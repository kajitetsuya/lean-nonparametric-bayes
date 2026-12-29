/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.OddDifference

/-! # Trace pairings in different orthogonal bases
Rosa, arXiv:2512.20503v1, Theorem 2. Real symmetric matrices can be diagonalized in
different bases without making any measurable eigenvector choices.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B U V : Matrix ι ι ℝ} {a b : ι → ℝ}

def Resolves (U : Matrix ι ι ℝ) (a : ι → ℝ) (A : Matrix ι ι ℝ) :=
  U * Uᵀ = 1 ∧ ∀ k : ℕ, A^k = U * diagonal (fun i => a i^k) * Uᵀ

theorem exists_resolve (h : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Resolves U h.eigenvalues A ∧ Uᵀ * U = 1 := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have h₁ : U * Uᵀ = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using h.eigenvectorUnitary.property.2
  have h₂ : Uᵀ * U = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using h.eigenvectorUnitary.property.1
  refine ⟨U,⟨h₁,fun k => ?_⟩,h₂⟩
  conv_lhs => rw [h.spectral_theorem,← map_pow,conjStarAlgAut_apply,Matrix.diagonal_pow]
  simp [U,Matrix.star_eq_conjTranspose]
  rfl

def mixed (U V T : Matrix ι ι ℝ) := Vᵀ * T * U

theorem trace_transpose_mul_eq_sum (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) (C D : Matrix ι ι ℝ) :
    trace (Cᵀ * D) = ∑ i, ∑ j, mixed U V C i j * mixed U V D i j := by
  have he : trace ((mixed U V C)ᵀ * mixed U V D) = trace (Cᵀ * D) := by
    unfold mixed
    rw [transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᵀ,hv,Matrix.one_mul,trace_mul_comm]
    simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [← he,trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem mixed_right_eq (hu : ∀ k : ℕ, A^k * U = U * diagonal (fun i => a i^k))
    (C : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    mixed U V (C * A^k) i j = mixed U V C i j * (a j)^k := by
  unfold mixed
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (A^k),hu,← Matrix.mul_assoc,mul_diagonal]

theorem mixed_eq (hv : ∀ k : ℕ, Vᵀ * B^k = diagonal (fun i => b i^k) * Vᵀ)
    (C : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    mixed U V (B^k * C) i j = (b i)^k * mixed U V C i j := by
  unfold mixed
  rw [← Matrix.mul_assoc,hv,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul,Matrix.mul_assoc Vᵀ C U]

end NonparametricBayes.EmpiricalGram
