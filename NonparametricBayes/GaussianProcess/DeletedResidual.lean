/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.EffectiveTrace

/-! # Leave-one-out bias from a rank-one comparison
Rosa, arXiv:2512.20503v1, Theorem 1. A comparator in the kernel space gives a
rank-one bound on its vector of values. The matrix estimate
only needs that finite comparison and an approximation residual.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

theorem ridge_bias_le (hm : M.PosSemidef) {h : I → ℝ} {b : ℝ}
    (hb₀ : 0 ≤ b) (hc : (b • M-outerRow h).PosSemidef) (g : I → ℝ) :
    let z := residual M *ᵥ g
    z ⬝ᵥ z ≤ (g-h) ⬝ᵥ (g-h)+b := by
  intro z
  have he : z ⬝ᵥ z + form M z = g ⬝ᵥ z := dotProduct_mulVec_residual_eq_dotProduct_mulVec hm g
  have hp := form_order_le hc z
  rw [form_eq_sq_dotProduct] at hp
  have hf : form (b • M) z = b*form M z := by
    rw [form,form,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [hf] at hp
  have ha : 0 ≤ form M z := by
    simpa only [form,star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hm).2 z
  have hb : 2*(h ⬝ᵥ z) ≤ b+form M z := by
    nlinarith [sq_nonneg (b-form M z)]
  have h₁ : 0 ≤ (g-h-z) ⬝ᵥ (g-h-z) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : (g-h-z) ⬝ᵥ (g-h-z) = (g-h) ⬝ᵥ (g-h) - 2*(g ⬝ᵥ z-h ⬝ᵥ z)+z ⬝ᵥ z := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub z,dotProduct_comm z (g-h),sub_dotProduct g h z]
    ring
  linarith

def deletedError (M : Matrix I I ℝ) (g : I → ℝ) (i : I) :=
  g i - ∑ j, deletedWeight M i j*g j

theorem deletedError_eq_mulVec_residual (hm : M.PosSemidef) (g : I → ℝ) (i : I) :
    deletedError M g i = (residual M *ᵥ g) i / residual M i i := by
  unfold deletedError
  simp_rw [deletedWeight_eq hm,sub_mul,div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  change g i - (((1 : Matrix I I ℝ) *ᵥ g) i - (residual M *ᵥ g) i/residual M i i) = _
  rw [one_mulVec,sub_sub_cancel]

theorem deleted_bias_le (hm : M.PosSemidef) {h : I → ℝ} {b C : ℝ}
    (hb : 0 ≤ b) (hc : (b • M-outerRow h).PosSemidef) (g : I → ℝ)
    (hC : ∀ i, 1+M i i ≤ C) :
    (∑ i, (deletedError M g i)^2) ≤ C^2*((g-h) ⬝ᵥ (g-h)+b) := by
  let z := residual M *ᵥ g
  have h₁ : z ⬝ᵥ z ≤ (g-h) ⬝ᵥ (g-h)+b := ridge_bias_le hm hb hc g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg C))
  rw [dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := delete_cost_le hm i (hC i)
  rw [smoother,Matrix.sub_apply,Matrix.one_apply_eq,sub_sub_cancel] at he
  rw [deletedError_eq_mulVec_residual hm,div_eq_mul_inv,mul_pow,mul_comm,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (inverse_positive hm i).le)
    he 2) (sq_nonneg _)

end NonparametricBayes.RidgeRegression
