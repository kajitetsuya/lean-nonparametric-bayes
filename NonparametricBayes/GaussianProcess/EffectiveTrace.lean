/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RidgeDeletion

/-! # Effective dimension from a finite head and an arbitrary tail
Rosa, arXiv:2512.20503v1, Theorem 1. The short list of features need not be linearly
independent. No spectral gap enters the bound.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M A B : Matrix I I ℝ}

theorem positive_trace (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ trace (A*B) := by
  obtain ⟨U,hU,_⟩ := exists_resolve hb.isHermitian
  have he : B = U * diagonal hb.isHermitian.eigenvalues * Uᵀ := by
    simpa using hU.2 1
  have hx := ha.conjTranspose_mul_mul_same U
  rw [conjTranspose_eq_transpose_of_trivial] at hx
  conv_rhs => rhs;rw [he]
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply,mul_diagonal]
  exact mul_nonneg hx.diag_nonneg (hb.eigenvalues_nonneg i)

theorem residual_trace_le (hm : M.PosSemidef) (ha : A.PosSemidef) :
    trace (residual M * A) ≤ trace A := by
  have h := positive_trace (posSemidef_smoother hm) ha
  rwa [smoother,Matrix.sub_mul,Matrix.one_mul,trace_sub,sub_nonneg] at h

theorem dotProduct_mulVec_residual_eq_dotProduct_mulVec (hm : M.PosSemidef) (v : I → ℝ) :
    let x := residual M *ᵥ v
    x ⬝ᵥ x + form M x = v ⬝ᵥ x := by
  intro x
  have he : (1+M) *ᵥ x = v := by
    rw [show x = residual M *ᵥ v from rfl,mulVec_mulVec,residual_right_eq_one hm,one_mulVec]
  rw [dotProduct_comm v,form,← dotProduct_add]
  exact congrArg (fun y => x ⬝ᵥ y) (by simpa only [add_mulVec,one_mulVec] using he)

theorem trace_residual_le_one (hm : M.PosSemidef) {v : I → ℝ}
    (hv : (M-outerRow v).PosSemidef) : trace (residual M * outerRow v) ≤ 1 := by
  let x := residual M *ᵥ v
  have hh := form_order_le hv x
  rw [form_eq_sq_dotProduct] at hh
  have he : x ⬝ᵥ x + form M x = v ⬝ᵥ x := dotProduct_mulVec_residual_eq_dotProduct_mulVec hm v
  have hp : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← form_eq_trace_outerRow]
  change v ⬝ᵥ x ≤ 1
  nlinarith

theorem trace_smoother_le_card (hm : M.PosSemidef) {J : Type*} [Fintype J]
    (v : J → I → ℝ) (ha : A.PosSemidef)
    (he : M = (∑ j, outerRow (v j)) + A) :
    trace (smoother M) ≤ Fintype.card J + trace A := by
  have h (j) : (M-outerRow (v j)).PosSemidef := by
    classical
    rw [he,← Finset.add_sum_erase _ _ (Finset.mem_univ j),add_assoc,add_sub_cancel_left]
    apply PosSemidef.add _ ha
    apply posSemidef_sum
    intro i _
    simpa [outerRow] using posSemidef_vecMulVec_self_star (v i)
  rw [← mul_smoother hm]
  conv_lhs => arg 1;rhs;rw [he]
  rw [Matrix.mul_add,trace_add,Finset.mul_sum,trace_sum]
  refine add_le_add ?_ (residual_trace_le hm ha)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => trace_residual_le_one hm (h j))

end NonparametricBayes.RidgeRegression
