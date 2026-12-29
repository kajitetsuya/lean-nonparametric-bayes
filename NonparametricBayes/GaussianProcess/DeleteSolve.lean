/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DeletedRisk

/-! # Uniqueness of the deleted kernel weights and nonnegative variance
Rosa, arXiv:2512.20503v1, Theorem 1. The zero-padded row is the solution of the linear
system on the training points. A Gram matrix of size one is
allowed, as are singular Gram matrices and zero posterior variance.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

def Solves (M : Matrix I I ℝ) (i : I) (w : I → ℝ) :=
  w i = 0 ∧ ∀ j, i ≠ j → ∑ k, w k*(1+M) k j = M i j

theorem deleted_solves (hm : M.PosSemidef) (i : I) : Solves M i (deletedWeight M i) :=
  ⟨by simp [deletedWeight],deleted_system_eq hm i⟩

theorem Solves.unique (hm : M.PosSemidef) {i : I} {u v : I → ℝ}
    (hu : Solves M i u) (hv : Solves M i v) : u = v := by
  let x := u-v
  have he : x ⬝ᵥ (1+M) *ᵥ x = 0 := by
    rw [dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : i = j
    · subst j
      simp [x,hu.1,hv.1]
    change (∑ k, (u k-v k)*(1+M) k j)*_ = _
    simp only [sub_mul,Finset.sum_sub_distrib,hu.2 j h,hv.2 j h,sub_self,zero_mul]
  by_contra h
  have hx : x ≠ 0 := sub_ne_zero.mpr h
  have hp := (posDef_one_add hm).dotProduct_mulVec_pos hx
  rw [star_trivial,he] at hp
  exact lt_irrefl _ hp

theorem Solves.prediction_eq (hm : M.PosSemidef) {i : I} {u : I → ℝ}
    (hu : Solves M i u) (y : I → ℝ) :
    ∑ j, u j*y j = ∑ j, deletedWeight M i j*y j := by
  rw [hu.unique hm (deleted_solves hm i)]

theorem deletedVariance_nonneg (hm : M.PosSemidef) {V : ℝ} (hv : 0 ≤ V) (i : I) :
    0 ≤ deletedVariance M V i := by
  rw [deletedVariance,sub_sum_eq_smoother hm]
  exact mul_nonneg hv (div_nonneg (smoother_mem_Icc_zero hm i).1 (inverse_positive hm i).le)

end NonparametricBayes.RidgeRegression
