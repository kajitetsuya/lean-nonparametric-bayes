/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.IndividualTests
public import NonparametricBayes.Contraction.ExponentialEvidence
public import NonparametricBayes.Selection.LayerBudget

/-! # Robust tests from two one-sided exponential moments
Han, arXiv:1704.07513v3, Lemma 2.1 and Assumption A, PDF pp. 5–6. Only one negative
tilt at a testing center and one positive tilt in each comparison
with that center are needed. The tilts need not be common.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

open Hellinger

variable {X Θ : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def LogTilt (P Q : Measure X) (r z : ℝ) : Prop :=
  P ≪ Q ∧ (∫⁻ x, ENNReal.ofReal (exp (r * llr P Q x)) ∂P) ≤ ENNReal.ofReal (exp z)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem logTilt_centered (ha : P ≪ Q) {r u v z : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (exp (r*(llr P Q x-u))) ∂P) ≤ ENNReal.ofReal (exp v))
    (hz : r*u+v ≤ z) : LogTilt P Q r z := by
  refine ⟨ha,?_⟩
  have he (x) : ENNReal.ofReal (exp (r*llr P Q x)) =
      ENNReal.ofReal (exp (r*u)) * ENNReal.ofReal (exp (r*(llr P Q x-u))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add];congr 2;ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hz)

theorem LogTilt.measure_setOf_le_le_layerDecay {s a b : ℝ} (hs : 0 < s)
    (h : LogTilt Q P (-s) (-(s*a+b))) :
    Q {x | layerDecay a ≤ P.rnDeriv Q x} ≤ layerDecay b := by
  have hm : Measurable (fun x => ENNReal.ofReal (exp (-s*llr Q P x))) := by fun_prop
  refine le_trans (b := Q {x | ENNReal.ofReal (exp (-s*a)) ≤
    ENNReal.ofReal (exp (-s*llr Q P x))}) ?_ ?_
  · apply measure_mono_ae
    filter_upwards [exp_neg_llr h.1,P.rnDeriv_lt_top Q] with x hx ht
    intro he
    have hr := ENNReal.toReal_mono ht.ne (show ENNReal.ofReal (exp (-a)) ≤ _ from he)
    rw [ENNReal.toReal_ofReal (exp_pos _).le,← hx,exp_le_exp] at hr
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith))
  refine (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top).trans
      ((ENNReal.div_le_div_right h.2 _).trans_eq ?_)
  rw [layerDecay,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
  congr 2
  ring

theorem LogTilt.measure_setOf_lt_le_layerDecay {r h b : ℝ} (hr : 0 < r) (ht : LogTilt P Q r (r*h-b))
    :
    P {x | Q.rnDeriv P x < layerDecay h} ≤ layerDecay b := by
  refine (likelihood_tail_exp_le ht.1 hr ht.2 h).trans_eq ?_
  rw [layerDecay]
  congr 2
  ring

theorem testable_layerDecay {K : Θ → Measure X} [∀ θ, IsProbabilityMeasure (K θ)] {U : Set Θ}
    {a b h s : ℝ} (hp : P ≪ Q) (hs : 0 < s)
    (hc : LogTilt Q P (-s) (-(s*a+(h+b))))
    (hu : ∀ θ ∈ U, ∃ r : ℝ, 0 < r ∧ LogTilt (K θ) Q r (r*h-b)) :
    Testable P K U (layerDecay a) (2*layerDecay b) := by
  let B := {x | P.rnDeriv Q x < layerDecay a}
  have hm : MeasurableSet B := measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const
  have hb : Q Bᶜ ≤ layerDecay (h+b) :=
    le_trans (measure_mono (show Bᶜ ⊆ {x | layerDecay a ≤ P.rnDeriv Q x} from
      fun x hx => le_of_not_gt (show ¬ P.rnDeriv Q x < layerDecay a from hx)))
        (hc.measure_setOf_le_le_layerDecay hs)
  refine ⟨B.indicator 1,measurable_const.indicator hm,fun x => ?_,?_,?_⟩
  · by_cases hh : x ∈ B <;> simp [hh]
  · rw [lintegral_indicator_one hm,← Measure.setLIntegral_rnDeriv' hp hm]
    exact (setLIntegral_mono' hm fun _ hx => le_of_lt hx).trans
      (by rw [setLIntegral_const];exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _))
  intro θ hθ
  obtain ⟨r,hr,hq⟩ := hu θ hθ
  have he : (fun x => 1-B.indicator (1 : X → ℝ≥0∞) x) = Bᶜ.indicator 1 := by
    ext x;by_cases hx : x ∈ B <;> simp [hx]
  rw [he,two_mul]
  refine (individual_tail_transfer_le (Q := Q) (f := Bᶜ.indicator (1 : X → ℝ≥0∞))
    (measurable_const.indicator hm.compl)
    (fun x => by by_cases hx : x ∈ B <;> simp [hx])
    (show layerDecay h ≠ 0 from (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    ENNReal.ofReal_ne_top).trans ?_
  rw [lintegral_indicator_one hm.compl]
  refine add_le_add (hq.measure_setOf_lt_le_layerDecay hr) ((mul_le_mul' le_rfl hb).trans_eq ?_)
  unfold layerDecay
  rw [neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top,one_mul]

end NonparametricBayes
