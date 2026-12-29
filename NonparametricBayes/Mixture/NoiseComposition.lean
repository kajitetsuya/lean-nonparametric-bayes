/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NoiseDensity

/-! # Composition of shifts
GV (2017), Lemmas 9.10–9.11, pp. 242–244. A distributional
identity for independent noise copies is sufficient for the
density identity almost everywhere under the reference measure.
-/
@[expose] public section
open MeasureTheory
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] [AddCommGroup X]
    [MeasurableAdd₂ X] {μ ν : Measure X} [Measure.IsAddRightInvariant μ]
    [SFinite μ] [IsProbabilityMeasure ν] {p : X → ℝ}

theorem IsUnitDensity.shiftAverage_ae_eq_shiftAverage (h : IsUnitDensity μ p) {a b c : X → X}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (he : (ν.prod ν).map (fun z => a z.1+b z.2) = ν.map c) :
    shiftAverage ν a (shiftAverage ν b p) =ᵐ[μ] shiftAverage ν c p := by
  have hm : Measurable (fun z : X × X => a z.1+b z.2) :=
    (ha.comp measurable_fst).add (hb.comp measurable_snd)
  have hi := h.integrable_shift_prod (ν := ν.prod ν) hm
  filter_upwards [hi.prod_right_ae] with x hx
  have hp : Measurable (fun y => p (x+y)) := h.1.comp (measurable_const.add measurable_id)
  have hh := congrArg (fun ρ => ∫ y, p (x+y) ∂ρ) he
  rw [integral_map hm.aemeasurable hp.aestronglyMeasurable,
    integral_map hc.aemeasurable hp.aestronglyMeasurable,integral_prod _ hx] at hh
  simpa only [shiftAverage,add_assoc] using hh

omit [IsProbabilityMeasure ν] in
theorem scaled_noise_sum_eq [Module ℝ X] [MeasurableConstSMul ℝ X]
    {u v : ℝ} (he : (ν.prod ν).map (fun z => z.1+u • z.2) = ν.map (v • ·)) (s : ℝ) :
    (ν.prod ν).map (fun z => s • z.1+(s*u) • z.2) = ν.map ((s*v) • ·) := by
  have hm : Measurable (fun z : X × X => z.1+u • z.2) :=
    measurable_fst.add ((measurable_const_smul u).comp measurable_snd)
  have hh := congrArg (Measure.map (s • ·)) he
  rw [Measure.map_map (measurable_const_smul s) hm,Measure.map_map (measurable_const_smul s)
    (measurable_const_smul v)] at hh
  simpa only [Function.comp_def,smul_add,smul_smul] using hh

omit [SFinite μ] in
theorem shiftAverage_ae_eq_smoothProfile [SigmaFinite μ]
    [Module ℝ X] [MeasurableConstSMul ℝ X] (h : IsUnitDensity μ p) (hn : ∀ x, 0 ≤ p x)
    {u v s : ℝ} (he : (ν.prod ν).map (fun z => z.1+u • z.2) = ν.map (v • ·))
    (hs : ν.map (s • ·) ≪ μ) :
    shiftAverage ν (fun z => (s*v) • z) p =ᵐ[μ]
      smoothProfile μ (noiseDensity μ (ν.map (s • ·))) (shiftAverage ν (fun z => (s*u) • z) p) := by
  have hm := (h.shift (ν := ν) (measurable_const_smul (s*u)) hn).1
  rw [smoothProfile_noise_map (measurable_const_smul s) hs hm]
  exact (h.shiftAverage_ae_eq_shiftAverage (measurable_const_smul s) (measurable_const_smul (s*u))
    (measurable_const_smul (s*v)) (scaled_noise_sum_eq he s)).symm

end NonparametricBayes
