/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.TransformShape
public import NonparametricBayes.Divergence.ConvexDeficit
public import NonparametricBayes.Divergence.VariationHellinger

/-! # Affinity, alpha divergence, and negative log transform
GV (2017), Lemma B.5(i)–(vi), p. 520. The logarithmic quantity here
uses (B.7), without division by one minus the order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X]

def alphaDivergence (P Q : Measure X) (t : ℝ) := 1 - hellingerTransform P Q t

def negativeLogTransform (P Q : Measure X) (t : ℝ) : ℝ≥0∞ :=
  if hellingerTransform P Q t = 0 then ∞ else ENNReal.ofReal (-log (hellingerTransform P Q t))

variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem transform_endpoints_le :
    hellingerTransform P Q 0 ≤ 1 ∧ hellingerTransform P Q 1 ≤ 1 := by
  have hp : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hq : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  rw [transform_zero_eq hp hq,transform_one_eq hp hq]
  exact ⟨(measureReal_mono (subset_univ _)).trans_eq probReal_univ,
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

theorem transform_le_one {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    hellingerTransform P Q t ≤ 1 :=
  unit_majorant_le (convexOn_transform P Q) (transform_endpoints_le P Q).1
    (transform_endpoints_le P Q).2 ht

theorem hellingerTransform_half_eq_affinity : hellingerTransform P Q (1/2) = affinity P Q := by
  have hp : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hq : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  rw [affinity_eq hp hq,hellingerTransform,
    integral_eq_lintegral_of_nonneg_ae (f := transformDensity P Q (P+Q) (1/2)) (Filter.Eventually.of_forall fun _ =>
      geometricKernel_nonneg _ _ _) (measurable_transformDensity P Q (P+Q) (1/2)).aestronglyMeasurable]
  simp only [transformDensity,geometricKernel_half ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    affinityDensity]

theorem two_mul_alphaDivergence_eq_toReal_hellingerSq : 2 * alphaDivergence P Q (1/2) =
    (hellingerSq P Q).toReal := by
  rw [alphaDivergence,hellingerTransform_half_eq_affinity,affinity]
  ring

theorem variation_affinity :
    tvDist P Q ^ 2 ≤ 4 * (1 - affinity P Q ^ 2) ∧
      1 - tvDist P Q / 2 ≤ affinity P Q := by
  unfold affinity
  have h := hellingerSq_le_etvDist P Q
  rw [← ofReal_tvDist] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal tvDist_nonneg] at ht
  constructor
  · linarith [tvDist_sq_le_hellinger P Q]
  · linarith

theorem alpha_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    min t (1-t) * (hellingerSq P Q).toReal ≤ alphaDivergence P Q t ∧
    alphaDivergence P Q t ≤ (hellingerSq P Q).toReal := by
  rw [← two_mul_alphaDivergence_eq_toReal_hellingerSq]
  exact convex_deficit_bounds (convexOn_transform P Q) (transform_endpoints_le P Q).1
    (transform_endpoints_le P Q).2 ht

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The upper bound at zero transform is infinity, also for disjoint laws. -/
theorem negativeLog_bounds (t : ℝ) :
    ENNReal.ofReal (alphaDivergence P Q t) ≤ negativeLogTransform P Q t ∧
    negativeLogTransform P Q t ≤ ENNReal.ofReal (alphaDivergence P Q t) /
      ENNReal.ofReal (hellingerTransform P Q t) := by
  unfold negativeLogTransform alphaDivergence
  rcases (transform_nonneg P Q t).eq_or_lt with e|h
  · rw [← e]
    simp
  rw [ite_eq_right h.ne', ← ENNReal.ofReal_div_of_pos h]
  have he : (1-hellingerTransform P Q t)/hellingerTransform P Q t =
      (hellingerTransform P Q t)⁻¹-1 := by
    rw [sub_div, one_div,div_self h.ne']
  rw [he]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos h]),
    ENNReal.ofReal_le_ofReal (by linarith [Real.one_sub_inv_le_log_of_pos h])⟩

end NonparametricBayes
