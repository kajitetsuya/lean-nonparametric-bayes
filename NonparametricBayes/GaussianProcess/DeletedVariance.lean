/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DeletedResidual

/-! # Integrated variance and heteroscedastic regression leverage
Rosa, arXiv:2512.20503v1, Theorem 1. Column sums of squared deleted weights bound the
aggregate contribution of each response variance. A truncation
level and arbitrary nonnegative remainders allow unbounded noise.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} {V C : ℝ}

def deletedVariance (M : Matrix I I ℝ) (V : ℝ) (i : I) :=
  V*(M i i - ∑ j, deletedWeight M i j*M j i)

theorem inv_residual_le (hm : M.PosSemidef) (i : I) (hc : 1+M i i ≤ C) :
    (residual M i i)⁻¹ ≤ C := by
  have h := delete_cost_le hm i hc
  rwa [smoother,Matrix.sub_apply,Matrix.one_apply_eq,sub_sub_cancel] at h

theorem sum_le_trace_smoother (hm : M.PosSemidef) (hv : 0 ≤ V) (hc : ∀ i, 1+M i i ≤ C) :
    (∑ i, deletedVariance M V i) ≤ C*V*trace (smoother M) := by
  rw [trace,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [deletedVariance,sub_sum_eq_smoother hm,div_eq_mul_inv,Matrix.diag_apply]
  linarith [mul_le_mul_of_nonneg_left (inv_residual_le hm i (hc i))
    (mul_nonneg hv (smoother_mem_Icc_zero hm i).1)]

theorem column_le (hm : M.PosSemidef) (hc : ∀ i, 1+M i i ≤ C) (j : I) :
    (∑ i, deletedWeight M i j ^ 2) ≤ C^2*smoother M j j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_smoother hm j) (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hij : j = i
  · rw [deletedWeight,ite_eq_left hij,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have he : smoother M i j = smoother M j i := by
    simpa using congrArg (fun A : Matrix I I ℝ => A j i) (isHermitian_smoother hm).eq
  rw [deletedWeight,ite_eq_right hij,div_eq_mul_inv,mul_pow,mul_comm,he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (inverse_positive hm i).le)
    (inv_residual_le hm i (hc i)) 2) (sq_nonneg _)

def noisePrice (M : Matrix I I ℝ) (v : I → ℝ) (i : I) :=
  ∑ j, (deletedWeight M i j)^2 * v j

theorem noise_le (hm : M.PosSemidef) (hc : ∀ i, 1+M i i ≤ C)
    {v d : I → ℝ} {B : ℝ} (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ i, v i ≤ B+d i) :
    (∑ i, noisePrice M v i) ≤ C^2*(B*trace (smoother M) + ∑ i, d i) := by
  unfold noisePrice
  rw [Finset.sum_comm,trace,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul,Matrix.diag_apply]
  refine (mul_le_mul_of_nonneg_right (column_le hm hc j) (hv j)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  have h := smoother_mem_Icc_zero hm j
  linarith [mul_le_mul_of_nonneg_left (hb j) h.1,mul_le_mul_of_nonneg_right h.2 (hd j)]

end NonparametricBayes.RidgeRegression
