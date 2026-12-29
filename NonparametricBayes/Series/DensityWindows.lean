/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovVersions
public import Mathlib.MeasureTheory.Group.Measure

/-! # From a one-sided survival bound to two-sided control
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Conditions (H1)–(H3), PDF pp. 4–5. This translation uses
symmetry, measurability, and the two stated inequalities. The
separate horseshoe argument works without a finite value at zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {H : Measure ℝ} [IsProbabilityMeasure H] {h : ℝ → ℝ} {A C q : ℝ}

omit [IsProbabilityMeasure H] in
theorem symmetric_density_eq (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hm : Measurable h) (hs : ∀ x, h (-x) = h x) :
    H.map Neg.neg = H := by
  ext S hS
  rw [Measure.map_apply measurable_neg hS,hh,withDensity_apply _ (hS.preimage measurable_neg),
    withDensity_apply _ hS,← lintegral_indicator (hS.preimage measurable_neg),
    ← lintegral_indicator hS]
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    (hm.ennreal_ofReal.indicator hS)
  refine Eq.trans (lintegral_congr fun x => ?_) he
  change (Neg.neg ⁻¹' S).indicator (fun x => ENNReal.ofReal (h x)) x =
    S.indicator (fun x => ENNReal.ofReal (h x)) (-x)
  by_cases hx : -x ∈ S <;> simp [hx,hs]

theorem weakTail_one_add_two_mul_of_one_tail (ha : 0 ≤ A) (hs : H.map Neg.neg = H)
    (ht : ∀ u : ℝ, 1 ≤ u → H (Ici u) ≤ ENNReal.ofReal (A/u)) :
    WeakTail H (1+2*A) := by
  refine ⟨by linarith,fun u hu => ?_⟩
  by_cases he : 1 ≤ u
  · have h : exceed u ⊆ (Neg.neg ⁻¹' Ici u) ∪ Ici u := by
      intro x hx
      change u < |x| at hx
      rcases lt_abs.mp hx with h|h
      · exact .inr h.le
      exact .inl (show u ≤ -x by linarith)
    refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply measurable_neg measurableSet_Ici,hs]
    refine (add_le_add (ht u he) (ht u he)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hu.le)
  exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr ((one_le_div hu).mpr (by linarith)))

theorem intervalFloor_and_weakTail_one_add_two_mul
    (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hm : Measurable h) (hs : ∀ x, h (-x) = h x) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (hl : ∀ x, 0 ≤ x → 0 < h x ∧ log (1/h x) ≤ logPrice C q x)
    (ha : 0 ≤ A) (ht : ∀ u : ℝ, 1 ≤ u →
      (∫⁻ x in Ici u, ENNReal.ofReal (h x)) ≤ ENNReal.ofReal (A/u)) :
    IntervalFloor H C q ∧ WeakTail H (1+2*A) := by
  have he (x) : h |x| = h x := by
    rcases le_total 0 x with hu|hu
    · rw [abs_of_nonneg hu]
    rw [abs_of_nonpos hu,hs]
  refine ⟨intervalFloor_log_density hh hc (by linarith) he hl,
    weakTail_one_add_two_mul_of_one_tail ha (symmetric_density_eq hh hm hs) fun u hu => ?_⟩
  rw [hh,withDensity_apply _ measurableSet_Ici]
  exact ht u hu

end NonparametricBayes.HeavyTailedSeries
