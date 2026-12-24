/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Quadratic

/-!
# Intrinsic Hellinger affinity

GV (2017), Lemma B.5(i), p. 520. The reference measure may give mass outside
both supports. The density identity extends the
two-measure version in `NonparametricBayes.Hellinger`.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}

/-- Replace the pairwise reference measure by any common σ-finite dominator. -/
theorem hellingerSq_reference [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite R]
    (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerSq P Q = ∫⁻ x, ENNReal.ofReal
      ((Real.sqrt ((P.rnDeriv R x).toReal) - Real.sqrt ((Q.rnDeriv R x).toReal))^2) ∂R := by
  let ρ := P + Q
  have hpr : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hqr : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hr : ρ ≪ R := hp.add_left hq
  let f := fun x => ENNReal.ofReal
    ((Real.sqrt ((P.rnDeriv ρ x).toReal) - Real.sqrt ((Q.rnDeriv ρ x).toReal))^2)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, f x ∂ρ) = _
  rw [← lintegral_rnDeriv_mul hr hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) hpr,
    Measure.rnDeriv_mul_rnDeriv (κ := R) hqr, Measure.rnDeriv_ne_top ρ R] with x h₁ h₂ ht
  unfold f
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    sqrt_sub_sqrt_sq_homogeneous ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  simp only [Pi.mul_apply] at h₁ h₂
  rw [h₁, h₂]

/-- Density of the geometric mean of two laws relative to a reference. -/
def affinityDensity (P Q R : Measure X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (P.rnDeriv R x).toReal * Real.sqrt (Q.rnDeriv R x).toReal)

theorem measurable_affinityDensity (P Q R : Measure X) :
    Measurable (affinityDensity P Q R) := by unfold affinityDensity; fun_prop

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Affinity is normalized to one at equality and zero for disjoint supports. -/
def affinity (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ :=
  1 - (hellingerSq P Q).toReal / 2

theorem affinity_nonneg (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ affinity P Q := by
  have h := ENNReal.toReal_mono (by norm_num) (hellingerSq_le_two P Q)
  norm_num at h
  unfold affinity
  linarith

theorem affinity_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    affinity P Q ≤ 1 :=
  sub_le_self _ (div_nonneg ENNReal.toReal_nonneg (by norm_num))

/-- GV B.5(i) as an extended nonnegative integral, with no pairwise AC assumption. -/
theorem hellingerSq_add_affinity [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerSq P Q + 2 * (∫⁻ x, affinityDensity P Q R x ∂R) = 2 := by
  have hm : Measurable (fun x => 2 * affinityDensity P Q R x) :=
    measurable_const.mul (measurable_affinityDensity P Q R)
  rw [hellingerSq_reference hp hq, ← lintegral_const_mul _ (measurable_affinityDensity P Q R),
    ← lintegral_add_right _ hm]
  calc
    _ = ∫⁻ x, P.rnDeriv R x + Q.rnDeriv R x ∂R := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top P R, Measure.rnDeriv_ne_top Q R] with x h₁ h₂
      dsimp only [affinityDensity]
      have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
          ENNReal.ofReal ((Real.sqrt a - Real.sqrt b)^2) +
            2 * ENNReal.ofReal (Real.sqrt a * Real.sqrt b) =
            ENNReal.ofReal a + ENNReal.ofReal b := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add ha hb]
        congr 1
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [h _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂]
    _ = _ := by
      rw [lintegral_add_left (Measure.measurable_rnDeriv _ _), Measure.lintegral_rnDeriv hp,
        Measure.lintegral_rnDeriv hq, measure_univ, measure_univ, one_add_one_eq_two]

theorem affinity_reference [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    affinity P Q = (∫⁻ x, affinityDensity P Q R x ∂R).toReal := by
  have h := hellingerSq_add_affinity hp hq
  have hf : hellingerSq P Q + 2 * (∫⁻ x, affinityDensity P Q R x ∂R) ≠ ∞ := by
    rw [h]; norm_num
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hf).1 (ENNReal.add_ne_top.mp hf).2,
    ENNReal.toReal_mul] at hr
  norm_num at hr
  unfold affinity
  linarith

end NonparametricBayes
