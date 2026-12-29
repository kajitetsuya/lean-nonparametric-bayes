/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.VariationHellinger
public import NonparametricBayes.Testing.ConvexBall
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # A metric with different radial and tangential scales
GV (2017), pp. 196–197, (8.2), and Theorem 10.3, pp. 272–274.
The metric is defined on the ambient space of all probability
laws. It retains distance from a fixed law and shrinks distances
on each of its variation spheres.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X]

def radialVariation (B P Q : Measure X) :=
  max (tvDist P Q / 64) |tvDist P B / 2 - tvDist Q B / 2|

variable (B P Q R : Measure X) [IsProbabilityMeasure B] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

omit [IsProbabilityMeasure B] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem radialVariation_nonneg : 0 ≤ radialVariation B P Q :=
  (abs_nonneg _).trans (le_max_right _ _)

omit [IsProbabilityMeasure B] in
theorem radialVariation_eq_zero_iff : radialVariation B P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have ht : tvDist P Q/64 ≤ 0 := (le_max_left _ _).trans_eq h
    exact tvDist_eq_zero_iff.mp (le_antisymm (by linarith) tvDist_nonneg)
  rintro rfl
  simp [radialVariation]

omit [IsProbabilityMeasure B] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem radialVariation_comm : radialVariation B P Q = radialVariation B Q P := by
  rw [radialVariation,radialVariation,tvDist_comm P Q,abs_sub_comm]

omit [IsProbabilityMeasure B] [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem radialVariation_triangle :
    radialVariation B P R ≤ radialVariation B P Q + radialVariation B Q R := by
  apply max_le
  · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    linarith [tvDist_triangle P Q R]
  exact (abs_sub_le _ (tvDist Q B/2) _).trans
    (add_le_add (le_max_right _ _) (le_max_right _ _))

omit [IsProbabilityMeasure B] in
theorem radialVariation_le : radialVariation B P Q ≤ tvDist P Q / 2 := by
  unfold radialVariation
  refine max_le (by linarith [show 0 ≤ tvDist P Q from tvDist_nonneg]) ?_
  have h := tvDist_triangle Q P B
  rw [tvDist_comm Q P] at h
  exact abs_le.mpr ⟨by linarith,by linarith [tvDist_triangle P Q B]⟩

omit [IsProbabilityMeasure B] in
theorem radialVariation_le_one : radialVariation B P Q ≤ 1 := by
  have h : tvDist P Q ≤ 2 := by simpa [probReal_univ,one_add_one_eq_two] using
    (tvDist_le_add (μ := P) (ν := Q))
  exact (radialVariation_le B P Q).trans (by linarith)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure B] in
theorem radialVariation_eq_tvDist : radialVariation B P B = tvDist P B / 2 := by
  rw [radialVariation,tvDist_self,zero_div,sub_zero,abs_of_nonneg (div_nonneg tvDist_nonneg (by norm_num : (0:ℝ) ≤ 2))]
  exact max_eq_right (by linarith [show 0 ≤ tvDist P B from tvDist_nonneg])

omit [IsProbabilityMeasure B] in
theorem radialVariation_le_one_div (h : tvDist P B = tvDist Q B) :
    radialVariation B P Q ≤ 1/32 := by
  have ht : tvDist P Q ≤ 2 := by simpa [probReal_univ,one_add_one_eq_two] using
    (tvDist_le_add (μ := P) (ν := Q))
  rw [radialVariation,h,sub_self,abs_zero]
  exact max_le (by linarith) (by norm_num)

end NonparametricBayes
