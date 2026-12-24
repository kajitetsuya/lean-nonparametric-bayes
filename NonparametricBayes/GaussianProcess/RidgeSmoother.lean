/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.PredictionEnergy

/-! # Residual and smoother matrices at unit penalty
Rosa, arXiv:2512.20503v1, Theorem 1, pp. 6 and 24–28. Divide the Gram matrix by the
working noise variance before applying these identities. No
positive lower bound on its eigenvalues is required.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

def residual (M : Matrix I I ℝ) := (1+M)⁻¹
def smoother (M : Matrix I I ℝ) := 1-residual M

omit [Fintype I] in
theorem regularized (h : M.PosSemidef) : (1+M).PosDef :=
  PosDef.one.add_posSemidef h

theorem residual_pos (h : M.PosSemidef) : (residual M).PosDef := (regularized h).inv

theorem residual_left (h : M.PosSemidef) : residual M * (1+M) = 1 :=
  nonsing_inv_mul _ ((regularized h).isUnit.map (detMonoidHom : Matrix I I ℝ →* ℝ))

theorem residual_right (h : M.PosSemidef) : (1+M) * residual M = 1 :=
  mul_nonsing_inv _ ((regularized h).isUnit.map (detMonoidHom : Matrix I I ℝ →* ℝ))

theorem smoother_mul (h : M.PosSemidef) : M * residual M = smoother M := by
  have he := residual_right h
  rw [Matrix.add_mul,Matrix.one_mul] at he
  exact eq_sub_of_add_eq' he

theorem mul_smoother (h : M.PosSemidef) : residual M * M = smoother M := by
  have he := residual_left h
  rw [Matrix.mul_add,Matrix.mul_one] at he
  exact eq_sub_of_add_eq' he

theorem smoother_symmetric (h : M.PosSemidef) : (smoother M).IsHermitian :=
  isHermitian_one.sub (residual_pos h).isHermitian

theorem shrink_identity (h : M.PosSemidef) :
    smoother M - (smoother M)^2 = residual M * M * residual M := by
  rw [mul_smoother h,sq]
  conv_lhs => rhs;rhs;rw [smoother]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]

theorem shrink_order (h : M.PosSemidef) :
    (smoother M - (smoother M)^2).PosSemidef := by
  have he := h.mul_mul_conjTranspose_same (residual M)
  rwa [(residual_pos h).isHermitian.eq,← shrink_identity h] at he

theorem smoother_pos (h : M.PosSemidef) : (smoother M).PosSemidef := by
  simpa only [sub_add_cancel] using (shrink_order h).add (sq_psd (smoother_symmetric h))

theorem shrink_square (h : M.PosSemidef) (i : I) :
    ∑ j, (smoother M i j)^2 ≤ smoother M i i := by
  have ht := (shrink_order h).diag_nonneg (i := i)
  rw [Matrix.sub_apply,sq,Matrix.mul_apply,sub_nonneg] at ht
  refine le_trans ?_ ht
  refine Finset.sum_le_sum fun j _ => ?_
  have he : smoother M j i = smoother M i j := by
    simpa using congrArg (fun A : Matrix I I ℝ => A i j) (smoother_symmetric h).eq
  rw [he,sq]

theorem diagonal_le (h : M.PosSemidef) (i : I) :
    smoother M i i ∈ Icc (0:ℝ) 1 := by
  refine ⟨(smoother_pos h).diag_nonneg (i := i),?_⟩
  rw [smoother,Matrix.sub_apply,Matrix.one_apply_eq]
  exact sub_le_self _ ((residual_pos h).posSemidef.diag_nonneg (i := i))

end NonparametricBayes.RidgeRegression
