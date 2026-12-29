/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RidgeSmoother

/-! # The cost of deleting a single observation
Rosa, arXiv:2512.20503v1, Theorem 1. The diagonal bound is local, so a uniform kernel
bound can be imposed after the matrix calculation. The deleted
linear system is indexed by the remaining observations.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

theorem inverse_diagonal_le (h : M.PosSemidef) (i : I) :
    1 ≤ (1+M i i)*residual M i i := by
  let a := 1+M i i
  have hp : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one h.diag_nonneg
  let D := 1-a • residual M
  have hd : Dᴴ = D := by
    rw [show D = (1 : Matrix I I ℝ)-a • residual M from rfl,conjTranspose_sub,
      conjTranspose_one,conjTranspose_smul,star_trivial,(posDef_residual h).isHermitian.eq]
  have he := ((posDef_one_add h).posSemidef.mul_mul_conjTranspose_same D).diag_nonneg (i := i)
  rw [hd] at he
  unfold D at he
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,residual_eq_one h,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,residual_right_eq_one
      h,Matrix.smul_mul,Matrix.one_mul,
    Matrix.sub_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,
    Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq] at he
  simp only [smul_eq_mul,mul_one] at he
  apply le_of_mul_le_mul_left _ hp
  unfold a at *
  linarith

theorem inverse_positive (h : M.PosSemidef) (i : I) :
    0 < residual M i i :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (inverse_diagonal_le h i))
    (add_nonneg zero_le_one h.diag_nonneg)

theorem delete_cost_le (h : M.PosSemidef) (i : I) {C : ℝ} (hc : 1+M i i ≤ C) :
    (1-smoother M i i)⁻¹ ≤ C := by
  rw [smoother,Matrix.sub_apply,Matrix.one_apply_eq,sub_sub_cancel]
  exact ((inv_le_iff_one_le_mul₀ (inverse_positive h i)).mpr
    (inverse_diagonal_le h i)).trans hc

def deletedWeight (M : Matrix I I ℝ) (i j : I) :=
  if j = i then 0 else smoother M i j / residual M i i

theorem deletedWeight_eq (h : M.PosSemidef) (i j : I) :
    deletedWeight M i j = (1 : Matrix I I ℝ) i j - residual M i j / residual M i i := by
  by_cases he : j = i
  · subst j
    simp [deletedWeight,(inverse_positive h i).ne']
  simp [deletedWeight,he,Ne.symm he,smoother,neg_div]

theorem deleted_system_eq (h : M.PosSemidef) (i j : I) (hij : i ≠ j) :
    ∑ k, deletedWeight M i k * (1+M) k j = M i j := by
  simp_rw [deletedWeight_eq h,sub_mul,div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Matrix.mul_apply,← Matrix.mul_apply,
    residual_eq_one h,Matrix.one_mul,Matrix.add_apply,Matrix.one_apply_ne hij,zero_div,
    zero_add,sub_zero]

theorem sub_sum_eq_smoother (h : M.PosSemidef) (i : I) :
    M i i - ∑ k, deletedWeight M i k * M k i =
      smoother M i i / residual M i i := by
  simp_rw [deletedWeight_eq h,sub_mul,div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Matrix.mul_apply,← Matrix.mul_apply,
    mul_smoother h,Matrix.one_mul,sub_sub_cancel]

end NonparametricBayes.RidgeRegression
