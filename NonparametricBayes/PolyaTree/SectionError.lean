/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Tactic.Linarith

/-! # Outer probability bounds for conditional integral comparisons
Castillo (2017), Theorem 3, pp. 2080–2081. The event of a large
difference may include a supremum over nonmeasurable index sets.
It suffices that each test be integrable under the two laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {P : Measure X} {ν : Measure U} [IsProbabilityMeasure ν]

theorem outer_section_error_le (A : Set (X × U)) {δ : ℝ} (hδ : 0 < δ) :
    P {x | ENNReal.ofReal δ ≤ ν (Prod.mk x ⁻¹' A)} ≤
      (P.prod ν) A / ENNReal.ofReal δ := by
  let B := toMeasurable (P.prod ν) A
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hm := measurable_measure_prodMk_left (ν := ν) hb
  have he : (P.prod ν) A = ∫⁻ x, ν (Prod.mk x ⁻¹' B) ∂P := by
    rw [← Measure.prod_apply hb,measure_toMeasurable]
  rw [he]
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top)
  intro x hx
  exact le_trans hx (measure_mono (preimage_mono (subset_toMeasurable _ _)))

theorem integral_error_le_of_gap {f g : U → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    {A : Set U} (hb : ∀ᵐ u ∂ν, |f u-g u| ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ᵐ u ∂ν, u ∉ A → |f u-g u| ≤ δ/2)
    (he : δ < |(∫ u, f u ∂ν) - ∫ u, g u ∂ν|) :
    ENNReal.ofReal (δ/4) ≤ ν A := by
  let B := toMeasurable ν A
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  let F := B.indicator (fun _ => (2:ℝ))
  have hi : Integrable F ν := (integrable_const _).indicator hm
  have ht : (∫ u, |f u-g u| ∂ν) ≤ ∫ u, δ/2+F u ∂ν := by
    refine integral_mono_ae (hf.sub hg).abs ((integrable_const _).add hi) ?_
    filter_upwards [hb,ha] with u hu hv
    by_cases hx : u ∈ B
    · simp only [F,indicator_of_mem hx]
      linarith
    simp only [F,indicator_of_notMem hx,add_zero]
    exact hv (fun hu' => hx (subset_toMeasurable ν A hu'))
  rw [← integral_sub hf hg] at he
  have hh := he.trans_le (abs_integral_le_integral_abs.trans ht)
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    show F = B.indicator (fun _ => (2:ℝ)) from rfl,integral_indicator hm,
    setIntegral_const,smul_eq_mul,Measure.real,measure_toMeasurable] at hh
  exact (ENNReal.ofReal_le_ofReal (by linarith : δ/4 ≤ (ν A).toReal)).trans
    ENNReal.ofReal_toReal_le

end NonparametricBayes
