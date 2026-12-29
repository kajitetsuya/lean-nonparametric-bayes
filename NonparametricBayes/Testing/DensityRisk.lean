/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Risk against a convex hull of densities
GV (2017), Proposition D.1, pp. 533–534. Densities are arbitrary
integrable representatives. The reference need not be finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q φ : X → ℝ}
    {S : Set (X → ℝ)} {a b u : ℝ}

def densityRisk (μ : Measure X) (p q φ : X → ℝ) (a b : ℝ) : ℝ :=
  a * (∫ x, φ x * p x ∂μ) + b * ∫ x, (1-φ x) * q x ∂μ

def densityOverlap (μ : Measure X) (p q : X → ℝ) (a b : ℝ) : ℝ :=
  ∫ x, min (a*p x) (b*q x) ∂μ

theorem integrable_test_mul (hm : Measurable φ) (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (hp : Integrable p μ) : Integrable (fun x => φ x * p x) μ :=
  hp.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun x =>
    by rw [Real.norm_of_nonneg (hu x).1]; exact (hu x).2)

omit [MeasurableSpace X] in
theorem test_complement_mem_Icc (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1) (x : X) :
    1 - φ x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hu x).2,sub_le_self _ (hu x).1⟩

theorem densityRisk_accept_eq (hm : Measurable φ) (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (hp : Integrable p μ) (hq : Integrable q μ) (a b : ℝ) :
    densityRisk μ p q (fun x => 1-φ x) a b =
      a * (∫ x, p x ∂μ) - ∫ x, φ x * (a*p x - b*q x) ∂μ := by
  have hi := integrable_test_mul hm hu hp
  have hj := integrable_test_mul hm hu hq
  have h1 : (fun x => (1-φ x)*p x) = fun x => p x - φ x*p x := by
    funext x; ring
  have h2 : (fun x => φ x * (a*p x - b*q x)) =
      fun x => a*(φ x*p x) - b*(φ x*q x) := by funext x; ring
  rw [densityRisk,h1,h2,integral_sub hp hi,integral_sub (hi.const_mul a) (hj.const_mul b)]
  simp only [sub_sub_cancel,integral_const_mul]
  ring

theorem integrable_density_min (hp : Integrable p μ) (hq : Integrable q μ) (a b : ℝ) :
    Integrable (fun x => min (a*p x) (b*q x)) μ :=
  (hp.const_mul a).inf (hq.const_mul b)

theorem densityOverlap_deficit_eq (hp : Integrable p μ) (hq : Integrable q μ) (a b : ℝ) :
    densityOverlap μ p q a b =
      a * (∫ x, p x ∂μ) - ∫ x, max (a*p x - b*q x) 0 ∂μ := by
  have hi : Integrable (fun x => a*p x - b*q x) μ := (hp.const_mul a).sub (hq.const_mul b)
  rw [densityOverlap,← integral_const_mul,← integral_sub (hp.const_mul a) hi.pos_part]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rcases le_total (a*p x) (b*q x) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]

theorem densityOverlap_L1_eq (hp : Integrable p μ) (hq : Integrable q μ) (a b : ℝ) :
    densityOverlap μ p q a b =
      (a * (∫ x, p x ∂μ) + b * (∫ x, q x ∂μ) - ∫ x, |a*p x - b*q x| ∂μ)/2 := by
  have hi : Integrable (fun x => a*p x + b*q x) μ := (hp.const_mul a).add (hq.const_mul b)
  have hj : Integrable (fun x => a*p x - b*q x) μ := (hp.const_mul a).sub (hq.const_mul b)
  rw [densityOverlap,← integral_const_mul,← integral_const_mul,
    ← integral_add (hp.const_mul a) (hq.const_mul b),← integral_sub hi hj.abs,← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rcases le_total (a*p x) (b*q x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem densityOverlap_le_risk (hm : Measurable φ) (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (hp : Integrable p μ) (hq : Integrable q μ) (a b : ℝ) :
    densityOverlap μ p q a b ≤ densityRisk μ p q φ a b := by
  have hi := integrable_test_mul hm hu hp
  have hj :=
      integrable_test_mul (φ := fun x => 1-φ x) (measurable_const.sub hm)
        (test_complement_mem_Icc hu) hq
  rw [densityRisk,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul a) (hj.const_mul b)]
  refine integral_mono (integrable_density_min hp hq a b)
    ((hi.const_mul a).add (hj.const_mul b)) ?_
  intro x
  dsimp
  linarith [mul_le_mul_of_nonneg_left (min_le_left (a*p x) (b*q x)) (hu x).1,
    mul_le_mul_of_nonneg_left (min_le_right (a*p x) (b*q x)) (test_complement_mem_Icc hu x).1]

end NonparametricBayes
