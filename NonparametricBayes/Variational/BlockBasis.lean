/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.BlockOrdering
public import NonparametricBayes.Variational.GridAssumptions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Completing the active direction in each design block
Nieman and Szabó, arXiv:2504.03321v1, (11), PDF p. 6.
Use Euclidean coordinates weighted by square roots of the atom
masses. The first vector, whenever prescribed, agrees with the
actual observation function on the whole block.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design

abbrev BlockSpace (b : ℕ) := EuclideanSpace ℝ (Fin (blockSize b))

def blockVector (b : ℕ) (f : Path) : BlockSpace b :=
  WithLp.toLp 2 (fun i => √(atomMass b)*f (b,i.val))

def inBlock (b : ℕ) (f : Path) := ∀ x : Point, x.1 ≠ b → f x = 0

theorem restrict_design_eq_rowLaw (b : ℕ) : design.restrict (block b) = rowLaw b := by
  ext S hs
  rw [Measure.restrict_apply hs,measure_design_eq_measure_rowLaw inter_subset_right,
      measure_rowLaw_eq,measure_rowLaw_eq]
  simp [block]

theorem block_integral {b : ℕ} {f : Path} (h : inBlock b f) :
    (∫ x, f x ∂design) = ∑ i : Fin (blockSize b), atomMass b * f (b,i.val) := by
  have he : (block b).indicator f = f := by
    ext x
    by_cases hx : x.1 = b
    · exact indicator_of_mem (show x ∈ block b from hx) f
    exact (indicator_of_notMem (show x ∉ block b from hx) f).trans (h x hx).symm
  have ht := integral_indicator (μ := design) (f := f) (Set.to_countable (block b)).measurableSet
  rw [he,restrict_design_eq_rowLaw] at ht
  rw [ht,rowLaw,integral_finsetSum_measure,Fin.sum_univ_eq_sum_range (fun i => atomMass b*f (b,i))]
  · exact Finset.sum_congr rfl fun _ _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (atomMass_pos _).le,smul_eq_mul]
  exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem integral_design_eq_inner {b : ℕ} {f : Path} (h : inBlock b f) (g : Path) :
    (∫ x, f x*g x ∂design) = ⟪blockVector b f,blockVector b g⟫ := by
  have hi : inBlock b (fun x => f x*g x) := fun x hx => by change f x*g x = 0;rw [h x hx,zero_mul]
  rw [block_integral hi,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change atomMass b*(f (b,i.val)*g (b,i.val)) =
    ⟪√(atomMass b)*f (b,i.val),√(atomMass b)*g (b,i.val)⟫
  rw [Real.inner_apply]
  linear_combination -f (b,i.val)*g (b,i.val)*sq_sqrt (atomMass_pos b).le

theorem inBlock_index_sub_one {m : ℕ} (S : Label m) (i : Axis m) :
    inBlock (index i-1) (basis S i) := by
  intro x hx
  apply indicator_of_notMem
  cases i with
  | none =>
    simp [index] at hx
    exact fun h => hx h.1
  | some j =>
    simp [index] at hx
    exact hx

def activeAxis (m b : ℕ) : Axis m := if h : b < m then some ⟨b,h⟩ else none

theorem activeAxis_index_eq {m b : ℕ} (hb : b ≤ m) : index (activeAxis m b) = b+1 := by
  unfold activeAxis
  split
  · rfl
  simp [index];omega

theorem activeAxis_eq {m : ℕ} (i : Axis m) : activeAxis m (index i-1) = i := by
  cases i with
  | none => simp [activeAxis,index]
  | some j => simp [activeAxis,index]

theorem norm_blockVector_eq_one {m b : ℕ} (S : Label m) (hb : b ≤ m) :
    ‖blockVector b (basis S (activeAxis m b))‖ = 1 := by
  have hi := inBlock_index_sub_one S (activeAxis m b)
  rw [activeAxis_index_eq hb,Nat.add_sub_cancel] at hi
  have he := orthonormal_eq S (activeAxis m b) (activeAxis m b)
  rw [integral_design_eq_inner hi,real_inner_self_eq_norm_sq,ite_eq_left rfl] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)

def initial (b : ℕ) : Fin (blockSize b) := ⟨0,blockSize_pos b⟩

theorem exists_initial_eq_blockVector {m : ℕ} (S : Label m) (b : ℕ) :
    ∃ B : OrthonormalBasis (Fin (blockSize b)) ℝ (BlockSpace b), b ≤ m →
      B (initial b) = blockVector b (basis S (activeAxis m b)) := by
  by_cases hb : b ≤ m
  · let u := blockVector b (basis S (activeAxis m b))
    have hu : Orthonormal ℝ (({initial b} : Set _).domRestrict (fun _ => u)) := by
      refine ⟨fun _ => norm_blockVector_eq_one S hb,?_⟩
      intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by simp [BlockSpace]) hu
    exact ⟨B,fun _ => hB _ rfl⟩
  exact ⟨EuclideanSpace.basisFun _ _,fun h => (hb h).elim⟩

end NonparametricBayes.SpikeSlabGrid
