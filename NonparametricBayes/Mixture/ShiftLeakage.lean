/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ShiftAverage
public import NonparametricBayes.Mixture.MomentEnvelope

/-! # Error bounds at zeros of a translated density
GV (2017), Lemma 9.11, pp. 243–244. On the positive set, a
relative increment estimate controls small changes. Applying
the estimate in reverse bounds the mass entering the zero set.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X]
    {μ : Measure X} [SFinite μ] [Measure.IsAddRightInvariant μ]
    {ν : Measure Z} [IsProbabilityMeasure ν] {a : Z → X} {p : X → ℝ}
    {B : X × Z → ℝ} {η : ℝ}

theorem IsUnitDensity.enter_zeros_le (hp : IsUnitDensity μ p) (ha : Measurable a)
    (hn : ∀ x, 0 ≤ p x) (hi : Integrable B (μ.prod ν))
    (h : ∀ᵐ w ∂μ.prod ν, 0 ≤ B w ∧
      (0 < p w.1 → p (w.1-a w.2) = 0 → p w.1 ≤ 2*B w)) :
    (∫ x in {x | p x = 0}, shiftAverage ν a p x ∂μ) ≤ 2*∫ w, B w ∂μ.prod ν := by
  have hs : MeasurableSet {x | p x = 0} := measurableSet_eq_fun hp.1 measurable_const
  rw [hp.shift_event_eq ha hs,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun w =>
    indicator_nonneg (fun _ _ => hn w.1) _) (hi.const_mul _) ?_
  filter_upwards [h] with w hw
  by_cases hz : p (w.1-a w.2) = 0
  · rw [indicator_of_mem (show w.1-a w.2 ∈ {x | p x = 0} from hz)]
    rcases (hn w.1).eq_or_lt with he | he
    · linarith [hw.1]
    exact hw.2 he hz
  rw [indicator_of_notMem (show w.1-a w.2 ∉ {x | p x = 0} from hz)]
  linarith [hw.1]

theorem IsUnitDensity.exists_shift_change (hp : IsUnitDensity μ p) (ha : Measurable a)
    (hn : ∀ x, 0 ≤ p x) (hη : η ≤ 1/2)
    (hi : Integrable B (μ.prod ν)) (hm : Measurable B)
    (h : ∀ᵐ w ∂μ.prod ν, 0 ≤ B w ∧ (0 < p w.1 →
      |p (w.1+a w.2)-p w.1| ≤ η*p w.1+B w ∧
      |p (w.1-a w.2)-p w.1| ≤ η*p w.1+B w)) :
    ∃ d : X → ℝ, Measurable d ∧ Integrable d μ ∧
      (∀ᵐ x ∂μ, 0 ≤ d x ∧ |shiftAverage ν a p x-p x| ≤ η*p x+d x) ∧
      (∫ x, d x ∂μ) ≤ 3*∫ w, B w ∂μ.prod ν := by
  let E := {x | p x = 0}
  have hs : MeasurableSet E := measurableSet_eq_fun hp.1 measurable_const
  have hq := hp.shift (ν := ν) ha hn
  have he : (∫ x in E, shiftAverage ν a p x ∂μ) ≤ 2*∫ w, B w ∂μ.prod ν := by
    apply hp.enter_zeros_le ha hn hi
    filter_upwards [h] with w hw
    refine ⟨hw.1,fun hw' hz => ?_⟩
    have ht := (hw.2 hw').2
    rw [hz,zero_sub,abs_neg,abs_of_pos hw'] at ht
    linarith [mul_le_mul_of_nonneg_right hη hw'.le]
  let b := fun x => ∫ z, B (x,z) ∂ν
  have hb : Measurable b := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hb' : Integrable b μ := hi.integral_prod_left
  have hj := hq.2.2.1.indicator hs
  refine ⟨fun x => b x+E.indicator (shiftAverage ν a p) x,hb.add (hq.1.indicator hs),
    hb'.add hj,?_,?_⟩
  · filter_upwards
      [Measure.ae_ae_of_ae_prod h,hi.prod_right_ae,
        (hp.integrable_shift_prod (ν := ν) ha).prod_right_ae,
      hq.2.1] with x hx hB hu hq'
    change Integrable (fun z => p (x+a z)) ν at hu
    have hb₀ : 0 ≤ b x := integral_nonneg_of_ae (hx.mono fun _ hz => hz.1)
    by_cases hx' : p x = 0
    · rw [indicator_of_mem (show x ∈ E from hx'),hx',mul_zero,sub_zero,abs_of_nonneg hq']
      exact ⟨add_nonneg hb₀ hq',by linarith⟩
    rw [indicator_of_notMem (show x ∉ E from hx'),add_zero]
    refine ⟨hb₀,?_⟩
    have ht : (∫ z, |p (x+a z)-p x| ∂ν) ≤ ∫ z, η*p x+B (x,z) ∂ν := by
      apply integral_mono_ae (hu.sub (integrable_const (p x))).abs ((integrable_const (η*p x)).add hB)
      exact hx.mono fun z hz => (hz.2 (lt_of_le_of_ne (hn x) (Ne.symm hx'))).1
    rw [integral_add (integrable_const _) hB,integral_const,probReal_univ,one_smul] at ht
    have hh := (abs_integral_le_integral_abs).trans ht
    rw [integral_sub hu (integrable_const _),integral_const,probReal_univ,one_smul] at hh
    exact hh
  rw [integral_add hb' hj,integral_indicator hs,show (∫ x, b x ∂μ) = _ from (integral_prod B hi).symm]
  linarith

end NonparametricBayes
