/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.BlockDesign
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Normalized disjoint features
Nieman and Szabó, arXiv:2504.03321v1, PDF p. 6, (10).
Only the positive eigenvalue part of a finite-rank process
is needed to represent its paths. The supports need not cover
the design space.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal Classical
namespace NonparametricBayes
variable {X J : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {U : J → Set X} {p : J → ℝ}

def DisjointFrame (P : Measure X) (U : J → Set X) (p : J → ℝ) :=
  (∀ i, MeasurableSet (U i)) ∧ (∀ i, 0 < p i) ∧
  (∀ i, P (U i) = ENNReal.ofReal (p i)) ∧ ∀ i j x, x ∈ U i → x ∈ U j → i = j

def cellVector (U : J → Set X) (p : J → ℝ) (i : J) :=
  (U i).indicator (fun _ => (√(p i))⁻¹)

omit [IsProbabilityMeasure P] in
theorem DisjointFrame.abs_cellVector_le_inv_sqrt (h : DisjointFrame P U p) (i : J) (x : X) :
    |cellVector U p i x| ≤ (√(p i))⁻¹ := by
  have hp := h.2.1 i
  by_cases hx : x ∈ U i
  · simp [cellVector,hx,abs_of_pos (by positivity : 0 < (√(p i))⁻¹)]
  simp [cellVector,hx]

omit [IsProbabilityMeasure P] in
theorem DisjointFrame.integral_cellVector_eq_ite (h : DisjointFrame P U p) (i j : J) [DecidableEq J]
    :
    (∫ x, cellVector U p i x * cellVector U p j x ∂P) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    have hp := h.2.1 i
    have he (x : X) : cellVector U p i x * cellVector U p i x =
        (U i).indicator (fun _ => (p i)⁻¹) x := by
      by_cases hx : x ∈ U i
      · rw [cellVector,indicator_of_mem hx,indicator_of_mem hx,← sq,inv_pow,sq_sqrt hp.le]
      simp [cellVector,hx]
    simp_rw [he]
    rw [integral_indicator (h.1 _),setIntegral_const,smul_eq_mul,measureReal_def,h.2.2.1,
      ENNReal.toReal_ofReal hp.le,mul_inv_cancel₀ hp.ne',ite_true]
  have hz (x : X) : cellVector U p i x * cellVector U p j x = 0 := by
    by_cases hx : x ∈ U i
    · have hy : x ∉ U j := fun hy => he (h.2.2.2 i j x hx hy)
      simp [cellVector,hy]
    simp [cellVector,hx]
  simp_rw [hz,ite_eq_right he,integral_zero]

variable [Fintype J]

def cellSeries (U : J → Set X) (p : J → ℝ) (z : J → ℝ) (x : X) :=
  ∑ i, z i * cellVector U p i x

omit [IsProbabilityMeasure P] in
theorem DisjointFrame.cellSeries_eq_sqrt (h : DisjointFrame P U p) (z : J → ℝ)
    {i : J} {x : X} (hx : x ∈ U i) :
    cellSeries U p z x = z i / √(p i) := by
  rw [cellSeries,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),cellVector,
    indicator_of_mem hx,div_eq_mul_inv]
  intro j _ hj
  rw [cellVector,indicator_of_notMem (fun hy => hj (h.2.2.2 j i x hy hx)),mul_zero]

omit [IsProbabilityMeasure P] in
theorem DisjointFrame.sq_cellSeries_eq_sum (h : DisjointFrame P U p) (z : J → ℝ) (x : X) :
    (cellSeries U p z x)^2 = ∑ i, (U i).indicator (fun _ => (z i)^2 / p i) x := by
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i,hi⟩ := hx
    rw [h.cellSeries_eq_sqrt z hi,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      indicator_of_mem hi,div_pow,sq_sqrt (h.2.1 i).le]
    exact fun j _ hj => indicator_of_notMem (fun hy => hj (h.2.2.2 j i x hy hi)) _
  push Not at hx
  simp [cellSeries,cellVector,hx]

theorem DisjointFrame.integral_sq_cellSeries_eq_sum (h : DisjointFrame P U p) (z : J → ℝ) :
    (∫ x, (cellSeries U p z x)^2 ∂P) = ∑ i, (z i)^2 := by
  simp_rw [h.sq_cellSeries_eq_sum z]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (h.1 i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := h.2.1 i
  rw [integral_indicator (h.1 _),setIntegral_const,smul_eq_mul,measureReal_def,h.2.2.1,
    ENNReal.toReal_ofReal hp.le,mul_div_cancel₀ _ hp.ne']

end NonparametricBayes
