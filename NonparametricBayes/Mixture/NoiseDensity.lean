/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ShiftAverage
public import NonparametricBayes.Mixture.SmoothingProfile

/-! # Translation smoothing from an absolutely continuous noise law
GV (2017), §9.4.1, pp. 242–244. The input-output density is the
noise density evaluated at the input minus the output. This
choice gives a positive shift when averaging a profile.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] [AddCommGroup X]
    [MeasurableAdd₂ X] {μ Q : Measure X}

def noiseDensity (μ Q : Measure X) (x y : X) := (Q.rnDeriv μ (x-y)).toReal

theorem smoothingDensity_noiseDensity [MeasurableNeg X] [SigmaFinite μ] [IsProbabilityMeasure Q]
    [Measure.IsNegInvariant μ] [Measure.IsAddLeftInvariant μ] (h : Q ≪ μ) :
    SmoothingDensity μ (noiseDensity μ Q) := by
  have hm := (Measure.measurable_rnDeriv Q μ).ennreal_toReal
  refine ⟨hm.comp (measurable_fst.sub measurable_snd),
    fun _ _ => ENNReal.toReal_nonneg,fun x => ?_⟩
  refine ⟨hm.comp (measurable_const.sub measurable_id),
    ae_of_all _ fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · exact (Measure.measurePreserving_sub_left μ x).integrable_comp_of_integrable
      (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := μ))
  exact (integral_sub_left_eq_self (fun y => (Q.rnDeriv μ y).toReal) μ x).trans
    ((Measure.integral_toReal_rnDeriv h).trans probReal_univ)

theorem smoothProfile_eq_integral [SigmaFinite μ] [IsProbabilityMeasure Q]
    [Measure.IsAddRightInvariant μ] (h : Q ≪ μ) (f : X → ℝ) (y : X) :
    smoothProfile μ (noiseDensity μ Q) f y = ∫ z, f (y+z) ∂Q := by
  have he := integral_add_right_eq_self (μ := μ)
    (fun x => f x*noiseDensity μ Q x y) y
  refine he.symm.trans ?_
  simp only [noiseDensity,add_sub_cancel_right]
  simp_rw [mul_comm (f _),add_comm _ y]
  exact integral_toReal_rnDeriv_mul h

theorem smoothProfile_noise_map [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {ν : Measure X} [IsProbabilityMeasure ν] {a : X → X} (ha : Measurable a)
    (h : ν.map a ≪ μ) {p : X → ℝ} (hp : Measurable p) :
    smoothProfile μ (noiseDensity μ (ν.map a)) p = shiftAverage ν a p := by
  have hi : IsProbabilityMeasure (ν.map a) :=
    ⟨by rw [Measure.map_apply ha MeasurableSet.univ,preimage_univ,measure_univ]⟩
  funext y
  have hm : Measurable (fun z => p (y+z)) := hp.comp (measurable_const.add measurable_id)
  exact (smoothProfile_eq_integral h p y).trans
      (integral_map ha.aemeasurable hm.aestronglyMeasurable)

end NonparametricBayes
