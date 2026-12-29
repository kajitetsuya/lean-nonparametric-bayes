/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.EmptyBlock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A fixed orthonormal system with growing row bound
Rosa, arXiv:2512.20503v1, Theorem 3. Take one design distribution throughout. The j-th
disjoint interval has reciprocal mass (j+1)(j+2) in zero-based
indexing. Only finitely many coordinates enter a fitted prefix.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram

/-- The uniform design law on `(0, 1]`. -/
def design : Measure ℝ := volume.restrict (Ioc 0 1)

theorem isProbabilityMeasure_design : IsProbabilityMeasure design := by
  constructor
  rw [design,Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample

def cell (j : ℕ) := Ioc (1/(j+2:ℝ)) (1/(j+1:ℝ))
def scale (j : ℕ) := (j+1:ℝ)*(j+2:ℝ)
/-- The normalized indicator of the interval `cell j`. -/
def basis (j : ℕ) := (cell j).indicator (fun _ => √(scale j))

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale;positivity

theorem measureReal_design_eq (j : ℕ) : design.real (cell j) = 1/scale j := by
  have hs : cell j ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (by positivity)
    (by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [design,measureReal_def,Measure.restrict_apply (show MeasurableSet (cell j) from measurableSet_Ioc),
    inter_eq_self_of_subset_left hs,cell,Real.volume_Ioc,
    show 1/(j+1:ℝ) - 1/(j+2:ℝ) = 1/scale j by unfold scale;field_simp;ring,
    ENNReal.toReal_ofReal (by have := scale_pos j;positivity)]

theorem cell_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (cell i) (cell j) := by
  have he (i j : ℕ) (hi : i < j) : Disjoint (cell i) (cell j) := by
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hi
    have hu := one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+2)
      (show (i:ℝ)+2 ≤ j+1 by linarith)
    exact Set.disjoint_left.mpr fun _ hx hy => hx.1.not_ge (hy.2.trans hu)
  exact (lt_or_gt_of_ne h).elim (he i j) fun hh => (he j i hh).symm

theorem basis_zero {j : ℕ} {x : ℝ} (h : x ∉ cell j) : basis j x = 0 :=
  indicator_of_notMem h _

theorem basis_sq (j : ℕ) :
    (fun x => basis j x ^ 2) = (cell j).indicator (fun _ => scale j) := by
  funext x
  by_cases h : x ∈ cell j
  · simp [basis,h,sq_sqrt (scale_pos j).le]
  simp [basis,h]

theorem integral_design_eq_ite (i j : ℕ) :
    (∫ x, basis i x*basis j x ∂design) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp_rw [← sq]
    rw [basis_sq,integral_indicator (show MeasurableSet (cell i) from measurableSet_Ioc),setIntegral_const,smul_eq_mul,
      measureReal_design_eq,one_div,inv_mul_cancel₀ (scale_pos i).ne',ite_eq_left trivial]
  rw [ite_eq_right h]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  change basis i x * basis j x = 0
  by_cases he : x ∈ cell i
  · rw [basis_zero (show x ∉ cell j from fun hh => Set.disjoint_left.mp
      (cell_disjoint h) he hh),mul_zero]
  rw [basis_zero he,zero_mul]

theorem row_le {J : ℕ} (x : ℝ) :
    (∑ j : Fin J, (basis j.val x)^2) ≤ J*((J:ℝ)+1) := by
  by_cases h : ∃ j : Fin J, x ∈ cell j.val
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · have hu : (i.val:ℝ)+1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      rw [basis,indicator_of_mem hi,sq_sqrt (scale_pos i.val).le,scale]
      exact mul_le_mul hu (by linarith) (by positivity) (by positivity)
    · intro j _ hj
      have he : x ∉ cell j.val := fun hx => Set.disjoint_left.mp
        (cell_disjoint (fun h => hj (Fin.ext h))) hx hi
      rw [basis_zero he];norm_num
    simp
  rw [Finset.sum_eq_zero (fun j _ => by
    rw [basis_zero (show x ∉ cell j.val from fun hx => h ⟨j,hx⟩)];norm_num)]
  positivity

end NonparametricBayes.UnseenBasis
