/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.FullModes
public import NonparametricBayes.Variational.CommonEvent

/-! # A complete polynomially bounded eigenbasis on the grid
Nieman and Szabó, arXiv:2504.03321v1, equations (10)–(13),
PDF p. 6. Number the modes from zero here, so that the bound
at index j uses (j+1)^4. All additional modes have eigenvalue zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design
variable {m : ℕ}

def eigenfunction (S : Label m) (j : ℕ) := fullVector S ((enumerateModes m).symm j)

theorem eigenfunction_eq_basis (S : Label m) {j : ℕ} (h : j ≤ m) :
    eigenfunction S j = basis S (activeAxis m j) := by
  have he : (enumerateModes m).symm j = ⟨j,initial j⟩ := by
    apply (enumerateModes m).injective
    rw [Equiv.apply_symm_apply]
    change j = modeNumber m ⟨j,initial j⟩
    simp [modeNumber,initial,h]
  rw [eigenfunction,he,fullVector,ite_eq_left (by exact ⟨h,rfl⟩)]

theorem eigenfunction_eq (S : Label m) (i : Axis m) :
    eigenfunction S (index i-1) = basis S i := by
  rw [eigenfunction_eq_basis S (Nat.sub_le_iff_le_add.mpr (index_le i)),activeAxis_eq]

theorem eigenfunction_orthonormal_eq (S : Label m) (i j : ℕ) :
    (∫ x, eigenfunction S i x*eigenfunction S j x ∂design) = if i = j then 1 else 0 := by
  rw [eigenfunction,eigenfunction,fullVector_orthogonal_eq]
  simp

theorem ae_eigenfunction_total_eq_zero (S : Label m) (f : Path)
    (h : ∀ j, (∫ x, eigenfunction S j x*f x ∂design) = 0) :
    ∀ᵐ x ∂design, f x = 0 := by
  refine ae_fullVector_total_eq_zero S f fun p => ?_
  simpa only [eigenfunction,Equiv.symm_apply_apply] using h (enumerateModes m p)

theorem abs_eigenfunction_le (S : Label m) (j : ℕ) (x : Point) :
    |eigenfunction S j x| ≤ 16*((j:ℝ)+1)^4 := by
  have he : modeNumber m ((enumerateModes m).symm j) = j := (enumerateModes m).apply_symm_apply j
  have hh := abs_fullVector_le_modeNumber S ((enumerateModes m).symm j) x
  rw [he] at hh
  exact hh

theorem integrable_sq_eigenfunction (S : Label m) (j : ℕ) :
    Integrable (fun y => (eigenfunction S j y)^2) design := by
  refine (integrable_const ((16*((j:ℝ)+1)^4)^2)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_eigenfunction_le S j x) 2

theorem integral_design_eq (S : Label m) (j : ℕ) (x : Point) :
    (∫ y, spikeCovariance S x y * eigenfunction S j y ∂design) =
      (if j ≤ m then (1:ℝ) else 0)*eigenfunction S j x := by
  by_cases h : j ≤ m
  · rw [eigenfunction_eq_basis S h,ite_eq_left h,one_mul]
    exact integral_design_eq_basis _ _ _
  have hh (i : Axis m) :
      (∫ y, basis S i y * eigenfunction S j y ∂design) = 0 := by
    have hi := index_le i
    rw [← eigenfunction_eq S i,eigenfunction_orthonormal_eq,ite_eq_right (by omega)]
  have hi (i : Axis m) : Integrable (fun y => basis S i y*eigenfunction S j y) design := by
    rw [← eigenfunction_eq S i]
    refine ((integrable_sq_eigenfunction S (index i-1)).add (integrable_sq_eigenfunction S j)).mono'
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
    constructor <;> nlinarith [sq_nonneg (eigenfunction S (index i-1) y + eigenfunction S j y),
      sq_nonneg (eigenfunction S (index i-1) y - eigenfunction S j y)]
  simp only [spikeCovariance,Finset.sum_mul,mul_assoc,ite_eq_right h,zero_mul]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul,hh,mul_zero,Finset.sum_const_zero]

end NonparametricBayes.SpikeSlabGrid
