/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # From a restricted unnormalized marginal to a global posterior
GV (2017), Theorems 12.8–9, pp. 371–376. An absolute event error and posterior leakage need no lower bound on the evidence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X : Type*} [MeasurableSpace X] {S P W : Measure X}
    [IsProbabilityMeasure S] [IsProbabilityMeasure P] [IsFiniteMeasure W]
    {c d e : ℝ}

/-- A local approximation need only minorize the actual posterior after
an unknown nonnegative rescaling. This allows extra mass even on the
good region, as long as the global leakage budget covers it. -/
def Captures (S W : Measure X) (c d : ℝ) : Prop :=
  0 ≤ c ∧ 1-d ≤ c*W.real univ ∧ ∀ A, MeasurableSet A → c*W.real A ≤ S.real A

theorem Captures.comparison_le (h : Captures S W c d)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hu : W.real univ ≤ 1+e)
    (hl : ∀ A, MeasurableSet A → P.real A ≤ W.real A + e) :
    tvDist S P ≤ 2*d+4*e := by
  obtain ⟨A,hA⟩ := exists_isHahnDecomposition S P
  rw [hA.tvDist_eq,measureReal_compl hA.measurableSet,
    measureReal_compl hA.measurableSet,probReal_univ,probReal_univ]
  have h₁ := h.2.2 A hA.measurableSet
  have h₂ := hl A hA.measurableSet
  rcases le_total c 1 with hc|hc
  · have h₃ := mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := W) (subset_univ A)) (sub_nonneg.mpr hc)
    linarith [h.2.1]
  linarith [le_mul_of_one_le_left (measureReal_nonneg (μ := W) (s := A)) hc]

theorem Captures.tv_le (h : Captures S W c d) (hd : 0 ≤ d)
    (hl : ∀ A, MeasurableSet A → |W.real A-P.real A| ≤ e) :
    tvDist S P ≤ 2*d+4*e := by
  have he := hl univ MeasurableSet.univ
  rw [probReal_univ (μ := P)] at he
  exact h.comparison_le hd ((abs_nonneg _).trans he) (by linarith [(abs_le.mp he).2])
    (fun A hA => by linarith [(abs_le.mp (hl A hA)).1])

variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

omit [IsFiniteMeasure W] in
theorem captures_map {f : Y → X} (hf : Measurable f) {B : Set Y}
    (hl : 1-d ≤ Q.real B) (hc : 0 ≤ c)
    (hm : ∀ A, MeasurableSet A → Q.real (B ∩ f ⁻¹' A) = c*W.real A) :
    Captures (Q.map f) W c d := by
  refine ⟨hc,?_,fun A hA => ?_⟩
  · rw [← hm univ MeasurableSet.univ,preimage_univ,inter_univ]
    exact hl
  rw [← hm A hA,measureReal_def,measureReal_def,Measure.map_apply hf hA]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)

end NonparametricBayes.LocalAsymptoticNormality
