/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GramProbability

/-! # Spectral control implies simultaneous quadratic inequalities
Rosa, arXiv:2512.20503v1, Theorems 2–3. Work directly with quadratic forms so the
sampling event controls every vector, including data-dependent
vectors, and no inverse empirical Gram matrix is needed.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B U : Matrix ι ι ℝ} {a : ι → ℝ} {t : ℝ}

def form (A : Matrix ι ι ℝ) (v : ι → ℝ) := v ⬝ᵥ A *ᵥ v

omit [DecidableEq ι] in
theorem form_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    form (A-B) v = form A v-form B v := by
  rw [form,form,form,sub_mulVec,dotProduct_sub]

theorem form_eq_dotProduct (t : ℝ) (v : ι → ℝ) :
    form (t • (1 : Matrix ι ι ℝ)) v = t*(v ⬝ᵥ v) := by
  rw [form,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]

omit [DecidableEq ι] in
theorem form_order_le (h : (A-B).PosSemidef) (v : ι → ℝ) : form B v ≤ form A v := by
  have he := (posSemidef_iff_dotProduct_mulVec.mp h).2 v
  rw [sub_mulVec,dotProduct_sub,star_trivial] at he
  exact sub_nonneg.mp he

theorem Resolves.abs_form_le_dotProduct (h : Resolves U a A) (ht : ∀ i, |a i| ≤ t) (v : ι → ℝ) :
    |form A v| ≤ t*(v ⬝ᵥ v) := by
  have he : A = U * diagonal a * Uᵀ := by simpa using h.2 1
  have hc : (t • (1 : Matrix ι ι ℝ)) = U * diagonal (fun _ => t) * Uᵀ := by
    have hs : (diagonal (fun _ : ι => t)) = t • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hs,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h.1]
  have hh (x y : ι → ℝ) (hxy : ∀ i, y i ≤ x i) :
      (U * diagonal x * Uᵀ - U * diagonal y * Uᵀ).PosSemidef := by
    have hd : (diagonal (fun i => x i-y i)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hxy i)
    simpa only [← diagonal_sub,Matrix.mul_sub,Matrix.sub_mul,conjTranspose_eq_transpose_of_trivial]
      using hd.mul_mul_conjTranspose_same U
  have hl : (-t) • (1 : Matrix ι ι ℝ) = U * diagonal (fun _ => -t) * Uᵀ := by
    rw [neg_smul,hc,← Matrix.neg_mul,← Matrix.mul_neg,← diagonal_neg]
  rw [abs_le,he]
  constructor
  · rw [← neg_mul,← form_eq_dotProduct,hl]
    exact form_order_le (hh _ _ fun i => (abs_le.mp (ht i)).1) v
  rw [← form_eq_dotProduct,hc]
  exact form_order_le (hh _ _ fun i => (abs_le.mp (ht i)).2) v

end NonparametricBayes.EmpiricalGram
