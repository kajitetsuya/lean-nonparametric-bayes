/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceDifference
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # Quadratic domination under an even-power trace
Rosa, arXiv:2512.20503v1, Theorem 2. The row bound can be replaced throughout by the
quadratic constraints on two positive semidefinite summands.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B Y : Matrix ι ι ℝ} {R : ℝ}

theorem even_trace_nonneg (ha : A.PosSemidef) (hy : Y.IsHermitian) (k : ℕ) :
    0 ≤ trace (A * Y^(2*k)) := by
  have h := (ha.mul_mul_conjTranspose_same (Y^k)).trace_nonneg
  rw [(hy.pow k).eq,trace_mul_cycle,← sq,← pow_mul,trace_mul_comm] at h
  rwa [Nat.mul_comm k 2] at h

theorem posSemidef_sq (ha : A.IsHermitian) : (A^2).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self A
  rwa [ha.eq,← sq] at h

theorem trace_dominated_le (ha : (R • B-A).PosSemidef) (hy : Y.IsHermitian) (k : ℕ) :
    trace (A * Y^(2*k)) ≤ R * trace (B * Y^(2*k)) := by
  have h := even_trace_nonneg ha hy k
  rwa [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,sub_nonneg] at h

theorem posSemidef_vecMulVec_sub_sq_vecMulVec {u : ι → ℝ} (hu : u ⬝ᵥ u ≤ R) :
    (R • vecMulVec u u - (vecMulVec u u)^2).PosSemidef := by
  have h : (vecMulVec u u).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star u
  rw [sq,vecMulVec_mul_vecMulVec,vecMulVec_smul,← sub_smul]
  exact h.smul (sub_nonneg.mpr hu)

theorem paired_squares_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hA : (R • A-A^2).PosSemidef) (hB : (R • B-B^2).PosSemidef)
    (hy : Y.IsHermitian) (k : ℕ) :
    trace ((A-B)^2 * Y^(2*k)) ≤ 2*R* (trace (A * Y^(2*k)) + trace (B * Y^(2*k))) := by
  have h := even_trace_nonneg (posSemidef_sq (ha.add hb)) hy k
  have he : (A-B)^2 = A^2 + A^2 + (B^2 + B^2) - (A+B)^2 := by
    simp only [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
    abel
  rw [he,Matrix.sub_mul,trace_sub]
  simp only [Matrix.add_mul,trace_add]
  linarith [trace_dominated_le hA hy k,trace_dominated_le hB hy k]

end NonparametricBayes.EmpiricalGram
