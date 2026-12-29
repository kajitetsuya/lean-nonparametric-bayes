/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.BlockBasis

/-! # Orthogonal completion of the finite Gaussian expansion
Nieman and Szabó, arXiv:2504.03321v1, (10) and (11), PDF p. 6.
Every function orthogonal to all the modes vanishes at every
positive atom. The additional eigenvectors have zero covariance
eigenvalue and polynomially bounded representatives.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design

variable {m : ℕ}

def completion (S : Label m) (b : ℕ) := (exists_initial_eq_blockVector S b).choose

def extendVector (b : ℕ) (u : BlockSpace b) (x : Point) :=
  if x.1 = b then (if h : x.2 < blockSize b then u ⟨x.2,h⟩ / √(atomMass b) else 0) else 0

def fullVector (S : Label m) (p : Mode) : Path :=
  if p.1 ≤ m ∧ p.2.val = 0 then basis S (activeAxis m p.1)
  else extendVector p.1 (completion S p.1 p.2)

theorem extendVector_block (b : ℕ) (u : BlockSpace b) :
    inBlock b (extendVector b u) := by
  intro x hx
  simp [extendVector,hx]

theorem extendVector_eq (b : ℕ) (u : BlockSpace b) : blockVector b (extendVector b u) = u := by
  ext i
  change √(atomMass b)*extendVector b u (b,i.val) = u i
  simp [extendVector,i.isLt]
  exact mul_div_cancel₀ _ (sqrt_pos.mpr (atomMass_pos b)).ne'

theorem inBlock_fst (S : Label m) (p : Mode) :
    inBlock p.1 (fullVector S p) := by
  unfold fullVector
  split
  · rename_i h
    have hi := inBlock_index_sub_one S (activeAxis m p.1)
    rwa [activeAxis_index_eq h.1,Nat.add_sub_cancel] at hi
  exact extendVector_block _ _

theorem fullVector_eq (S : Label m) (p : Mode) :
    blockVector p.1 (fullVector S p) = completion S p.1 p.2 := by
  unfold fullVector
  split
  · rename_i h
    have he : p.2 = initial p.1 := Fin.ext h.2
    rw [he]
    exact ((exists_initial_eq_blockVector S p.1).choose_spec h.1).symm
  exact extendVector_eq _ _

theorem fullVector_orthogonal_eq (S : Label m) (p q : Mode) :
    (∫ x, fullVector S p x * fullVector S q x ∂design) = if p = q then 1 else 0 := by
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  by_cases he : b = c
  · subst c
    rw [integral_design_eq_inner (inBlock_fst _ _),fullVector_eq]
    change ⟪completion S b i,blockVector b (fullVector S ⟨b,j⟩)⟫ = _
    rw [fullVector_eq S ⟨b,j⟩]
    simpa using (orthonormal_iff_ite.mp (completion S b).orthonormal i j)
  have hz (x : Point) : fullVector S ⟨b,i⟩ x * fullVector S ⟨c,j⟩ x = 0 := by
    by_cases hx : x.1 = b
    · rw [inBlock_fst S ⟨c,j⟩ x (by exact hx.trans_ne he),mul_zero]
    rw [inBlock_fst S ⟨b,i⟩ x hx,zero_mul]
  simp_rw [hz,integral_zero,ite_eq_right (show (⟨b,i⟩ : Mode) ≠ ⟨c,j⟩ from
    fun hh => he (congrArg Sigma.fst hh))]

theorem ae_fullVector_total_eq_zero (S : Label m) (f : Path)
    (h : ∀ p, (∫ x, fullVector S p x * f x ∂design) = 0) :
    ∀ᵐ x ∂design, f x = 0 := by
  have he (b : ℕ) : blockVector b f = 0 := by
    have hu (i : Fin (blockSize b)) : ⟪completion S b i,blockVector b f⟫ = 0 := by
      have hi := h ⟨b,i⟩
      rw [integral_design_eq_inner (inBlock_fst _ _),fullVector_eq] at hi
      exact hi
    have hh := (completion S b).sum_repr' (blockVector b f)
    simp_rw [hu,zero_smul,Finset.sum_const_zero] at hh
    exact hh.symm
  have hz (b i : ℕ) (hi : i < blockSize b) : f (b,i) = 0 := by
    have hh := congrArg (fun u : BlockSpace b => u ⟨i,hi⟩) (he b)
    change √(atomMass b) * f (b,i) = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (sqrt_pos.mpr (atomMass_pos b)).ne'
  rw [ae_iff,design,Measure.sum_apply _ (Set.to_countable _).measurableSet]
  refine tsum_eq_zero_iff.mpr fun b => ?_
  rw [measure_rowLaw_eq]
  exact Finset.sum_eq_zero fun i hi => ite_eq_right (not_not_intro (hz b i (Finset.mem_range.mp hi)))

theorem inv_sqrt_atomMass_le (b : ℕ) : (√(atomMass b))⁻¹ ≤ 2*((b:ℝ)+1)^6 := by
  have hp := atomMass_pos b
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,sq_sqrt hp.le,atomMass,blockMass,blockSize]
  push_cast
  have hh : (b:ℝ)+2 ≤ 2*(b+1) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  field_simp
  nlinarith

theorem abs_fullVector_le_modeNumber (S : Label m) (p : Mode) (x : Point) :
    |fullVector S p x| ≤ 16*((modeNumber m p:ℝ)+1)^4 := by
  by_cases h : p.1 ≤ m ∧ p.2.val = 0
  · rw [fullVector,ite_eq_left h,modeNumber,ite_eq_left h]
    have hh := abs_basis_le S (activeAxis m p.1) x
    rw [activeAxis_index_eq h.1,Nat.cast_add_one] at hh
    linarith [show 0 ≤ ((p.1:ℝ)+1)^4 by positivity]
  have hi : ((p.1:ℝ)+1)^2 ≤
      2*((modeNumber m p:ℝ)+1) := by exact_mod_cast sq_index_le_modeNumber m p h
  have hw : 2*((p.1:ℝ)+1)^6 ≤ 16*((modeNumber m p:ℝ)+1)^4 := by
    have hh := pow_le_pow_left₀ (sq_nonneg _) hi 3
    have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ (modeNumber m p:ℝ)+1 by simp) (by decide : 3 ≤ 4)
    linarith
  refine le_trans ?_ ((inv_sqrt_atomMass_le _).trans hw)
  rw [fullVector,ite_eq_right h,extendVector]
  split
  · split
    · rename_i hx
      have hn := PiLp.norm_apply_le (completion S p.1 p.2) (⟨x.2,hx⟩ : Fin (blockSize p.1))
      rw [Real.norm_eq_abs,(completion S p.1).orthonormal.1] at hn
      rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hn
    rw [abs_zero];positivity
  rw [abs_zero];positivity

end NonparametricBayes.SpikeSlabGrid
