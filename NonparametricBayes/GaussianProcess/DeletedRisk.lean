/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DeletedVariance

/-! # A leave-one-out posterior oracle bound at every design
Rosa, arXiv:2512.20503v1, Theorem 1. Split the kernel into an arbitrary finite head and
a residual matrix. The truth need only be approximable. The
conditional response covariance and working noise may differ.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I : Type*} [Fintype I] [DecidableEq I]

def deletedRisk (M : Matrix I I ℝ) (g v : I → ℝ) (V : ℝ) (i : I) :=
  (deletedError M g i)^2 + noisePrice M v i + deletedVariance M V i

def oracle (C V B err rank tail rest : ℝ) :=
  C^2*(err+rest) + (C^2*B+C*V)*(rank+tail)

theorem sum_le_oracle {M A : Matrix I I ℝ} {V b C B : ℝ}
    (hm : M.PosSemidef) (hv : 0 ≤ V) (hc : 0 ≤ C) (hC : ∀ i, 1+M i i ≤ C)
    {J : Type*} [Fintype J] (u : J → I → ℝ)
    (ha : A.PosSemidef) (he : M = (∑ j, outerRow (u j)) + A)
    (g : I → ℝ) {h : I → ℝ} (hb : 0 ≤ b) (hh : (b • M-outerRow h).PosSemidef)
    {v d : I → ℝ} (hw : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (hB : 0 ≤ B) (hl : ∀ i, v i ≤ B+d i) :
    (∑ i, deletedRisk M g v V i) ≤
      oracle C V B ((g-h) ⬝ᵥ (g-h)+b) (Fintype.card J) (trace A) (∑ i, d i) := by
  simp only [deletedRisk,Finset.sum_add_distrib]
  have ht := trace_smoother_le_card hm u ha he
  unfold oracle
  linarith [deleted_bias_le hm hb hh g hC,sum_le_trace_smoother hm hv hC,noise_le hm hC hw hd hl,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C^2*B+C*V)]

omit [DecidableEq I] in
theorem posSemidef_head_features {J : Type*} [Fintype J] {A : Matrix I I ℝ} (ha : A.PosSemidef)
    (u : J → I → ℝ) (v : J → ℝ) {b : ℝ} (hb : (∑ j, (v j)^2) ≤ b) :
    let h : I → ℝ := fun i => ∑ j, v j*u j i
    (b • ((∑ j, outerRow (u j))+A) - outerRow h).PosSemidef := by
  intro h
  have hp := posSemidef_sum (s := Finset.univ) (x := fun j => outerRow (u j))
    (fun j _ => by simpa [outerRow] using posSemidef_vecMulVec_self_star (u j))
  have hb' : 0 ≤ b := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hb
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨((hp.add ha).smul hb').isHermitian.sub
    (row_hermitian h),fun x => ?_⟩
  rw [star_trivial]
  change 0 ≤ form (b • ((∑ j, outerRow (u j))+A) - outerRow h) x
  rw [form_sub,form_eq_sq_dotProduct,sub_nonneg]
  have h₁ : h ⬝ᵥ x = ∑ j, v j*(u j ⬝ᵥ x) := by
    unfold dotProduct h
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have h₂ : form (∑ j, outerRow (u j)) x = ∑ j, (u j ⬝ᵥ x)^2 := by
    simp_rw [← form_eq_sq_dotProduct]
    simp only [form,sum_mulVec,dotProduct_sum]
  have h₃ : 0 ≤ form A x := by
    simpa only [form,star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp ha).2 x
  rw [h₁,form,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,dotProduct_add]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j => u j ⬝ᵥ x)).trans ?_
  apply mul_le_mul hb _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb'
  exact h₂.symm.trans_le (le_add_of_nonneg_right h₃)

end NonparametricBayes.RidgeRegression
