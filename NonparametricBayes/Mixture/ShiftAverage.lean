/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging translates and changes of variables
GV (2017), Lemma 9.11, pp. 243–244. For an arbitrary noise
law, the mass assigned to an event can be computed by moving
the event instead of translating the initial density.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [AddCommGroup X] [MeasurableAdd₂ X]
    {μ : Measure X} [SFinite μ] [Measure.IsAddRightInvariant μ]
    {ν : Measure Z} [IsProbabilityMeasure ν] {a : Z → X} {p : X → ℝ}

def shiftAverage (ν : Measure Z) (a : Z → X) (p : X → ℝ) (x : X) :=
  ∫ z, p (x+a z) ∂ν

theorem IsUnitDensity.integrable_shift_prod (hp : IsUnitDensity μ p) (ha : Measurable a) :
    Integrable (fun w : X × Z => p (w.1+a w.2)) (μ.prod ν) := by
  have hm : Measurable (fun w : X × Z => p (w.1+a w.2)) := by
    exact hp.1.comp (measurable_fst.add (ha.comp measurable_snd))
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun z => ?_
    exact (measurePreserving_add_right μ (a z)).integrable_comp_of_integrable hp.2.2.1
  refine (integrable_const (∫ x, ‖p x‖ ∂μ)).congr (ae_of_all _ fun z => ?_)
  exact (integral_add_right_eq_self (μ := μ) (fun x => ‖p x‖) (a z)).symm

theorem IsUnitDensity.shift (hp : IsUnitDensity μ p) (ha : Measurable a)
    (hn : ∀ x, 0 ≤ p x) : IsUnitDensity μ (shiftAverage ν a p) := by
  have hi := hp.integrable_shift_prod (ν := ν) ha
  have hm : Measurable (fun w : X × Z => p (w.1+a w.2)) :=
    hp.1.comp (measurable_fst.add (ha.comp measurable_snd))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    ae_of_all _ fun x => integral_nonneg fun _ => hn _,hi.integral_prod_left,?_⟩
  unfold shiftAverage
  rw [integral_integral_swap (f := fun x z => p (x+a z)) hi]
  simp_rw [integral_add_right_eq_self p,hp.2.2.2]
  simp

theorem IsUnitDensity.shift_event_eq [MeasurableNeg X] (hp : IsUnitDensity μ p) (ha : Measurable a)
    {E : Set X} (hE : MeasurableSet E) :
    (∫ x in E, shiftAverage ν a p x ∂μ) =
      ∫ w : X × Z, E.indicator (fun _ => p w.1) (w.1-a w.2) ∂μ.prod ν := by
  let b := fun w : X × Z => E.indicator (fun _ => p (w.1+a w.2)) w.1
  let c := fun w : X × Z => E.indicator (fun _ => p w.1) (w.1-a w.2)
  have hb : Integrable b (μ.prod ν) :=
    (hp.integrable_shift_prod ha).indicator (hE.preimage measurable_fst)
  have hc : Integrable c (μ.prod ν) :=
    (hp.2.2.1.comp_fst ν).indicator (hE.preimage (measurable_fst.sub (ha.comp measurable_snd)))
  have he (x : X) : E.indicator (shiftAverage ν a p) x = ∫ z, b (x,z) ∂ν := by
    by_cases hx : x ∈ E <;> simp [hx,b,shiftAverage]
  rw [← integral_indicator hE,show E.indicator (shiftAverage ν a p) = _ from funext he,
    ← integral_prod b hb,integral_prod_symm b hb,integral_prod_symm c hc]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hv := integral_add_right_eq_self (μ := μ) (fun x => c (x,z)) (a z)
  simpa only [b,c,add_sub_cancel_right] using hv

end NonparametricBayes
