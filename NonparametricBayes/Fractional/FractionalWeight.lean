/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerOrientation
public import NonparametricBayes.Fractional.FractionalScalar
public import NonparametricBayes.Fractional.CalibratedUpdate

/-! # Calibration using the candidate-first Hellinger transform
GV (2017), Theorem 8.43, pp. 227–228. The disjoint-support branch
has infinite divergence but zero update weight under the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def powerWeight (u : ℝ≥0∞) (a : ℝ) := ENNReal.ofReal (u.toReal^a)

theorem numerator_mass_le (Q P : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫⁻ y, ENNReal.ofReal (Q.rnDeriv P y).toReal ∂P) ≤ 1 := by
  refine le_trans (lintegral_mono fun _ => ENNReal.ofReal_toReal_le) ?_
  exact (Measure.lintegral_rnDeriv_le (μ := Q) (ν := P)).trans_eq measure_univ

theorem lintegral_powerWeight_le_one (Q P : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    {s β : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hb : β ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x, powerWeight (Q.rnDeriv P x) ((1-s)+s*β) *
      expLoss (ENNReal.ofReal s * negativeLogTransform Q P β) ∂P) ≤ 1 := by
  have ht := lintegral_eq_ofReal_hellingerTransform P Q hb
  by_cases h : hellingerTransform Q P β = 0
  · rw [h,ENNReal.ofReal_zero] at ht
    have he := (lintegral_eq_zero_iff (by fun_prop)).mp ht
    refine (le_of_eq (b := (0:ℝ≥0∞)) ?_).trans zero_le_one
    apply (lintegral_eq_zero_iff (by unfold powerWeight;fun_prop)).mpr
    filter_upwards [he] with x hx
    have h0 : (Q.rnDeriv P x).toReal = 0 := by
      by_contra hn
      have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)) β
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hx
    have ha := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs') (mul_pos hs hb.1)
    simp [powerWeight,h0,Real.zero_rpow ha.ne']
  rw [negativeLogTransform,ite_eq_right h]
  exact fractional_calibration_le (Measure.measurable_rnDeriv Q P).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (numerator_mass_le Q P)
    (lt_of_le_of_ne (transform_nonneg Q P β) (Ne.symm h)) (transform_le_one Q P (Ioo_subset_Icc_self hb))
    hs hs' hb.1 ht

variable {q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {w : X → Θ → ℝ≥0∞}

theorem measurable_candidate_transform (hm : Measurable (Function.uncurry w))
    (he : ∀ θ, (fun x => w x θ) =ᵐ[P] (q θ).rnDeriv P)
    {β : ℝ} (hb : β ∈ Ioo (0:ℝ) 1) :
    Measurable (fun θ => hellingerTransform (q θ) P β) := by
  have hw : Measurable (Function.uncurry (fun x θ => powerWeight (w x θ) β)) :=
    (hm.ennreal_toReal.pow_const β).ennreal_ofReal
  have hh (θ) : (∫⁻ x, powerWeight (w x θ) β ∂P).toReal = hellingerTransform (q θ) P β := by
    have heq : (∫⁻ x, powerWeight (w x θ) β ∂P) = ENNReal.ofReal (hellingerTransform (q θ) P β) := by
      refine Eq.trans (lintegral_congr_ae ?_) (lintegral_eq_ofReal_hellingerTransform P (q θ) hb)
      filter_upwards [he θ] with x hx
      simp only [powerWeight,hx]
    rw [heq,ENNReal.toReal_ofReal (transform_nonneg _ _ _)]
  simp_rw [← hh]
  exact (hw.lintegral_prod_left (μ := P)).ennreal_toReal

theorem measurable_negativeLogTransform (hm : Measurable (Function.uncurry w))
    (he : ∀ θ, (fun x => w x θ) =ᵐ[P] (q θ).rnDeriv P)
    {β : ℝ} (hb : β ∈ Ioo (0:ℝ) 1) :
    Measurable (fun θ => negativeLogTransform (q θ) P β) := by
  have hh := measurable_candidate_transform hm he hb
  unfold negativeLogTransform
  exact Measurable.ite (hh (measurableSet_singleton _)) measurable_const hh.log.neg.ennreal_ofReal

end NonparametricBayes
