/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BlockSpread

/-! # A uniform exponential loss bound on one coordinate
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. A large true coefficient pays its
squared size in the exponent. All other coordinates have a common
chance of a nonnegligible posterior error.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw
variable {H : Measure ℝ} [IsProbabilityMeasure H] {t s b g : ℝ}

def dampRisk (H : Measure ℝ) [IsProbabilityMeasure H] (s t g : ℝ) :=
  ∫⁻ y, ∫⁻ f, damp t g f ∂reverseLaw (scaleLaw H s) t y ∂observe t g

def discount := ENNReal.ofReal (1-exp (-1))

def gain (H : Measure ℝ) (b : ℝ) :=
  discount*floorMass H b * gaussianReal 0 1 (Icc (-1) 1)

theorem discount_pos : 0 < discount :=
  ENNReal.ofReal_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

theorem gain_pos (hh : 0 < H (remote b)) : 0 < (gain H b).toReal := by
  have he : 0 < gaussianReal 0 1 (Icc (-1) 1) := by
    by_contra! h
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)
      (le_bot_iff.mp h)
    rw [Real.volume_Icc] at hz
    norm_num at hz
  refine ENNReal.toReal_pos ?_ ?_
  · have hf : 0 < floorMass H b :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hh.ne'
    exact (ENNReal.mul_pos (ENNReal.mul_pos discount_pos.ne' hf.ne').ne' he.ne').ne'
  unfold gain floorMass discount
  finiteness

theorem damp_le (t g f : ℝ) : damp t g f ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

theorem damp_add_discount_le_one (t g f : ℝ) :
    damp t g f + discount*(separated t g).indicator 1 f ≤ 1 := by
  by_cases h : f ∈ separated t g
  · rw [indicator_of_mem h,Pi.one_apply,mul_one,damp,discount,
      ← ENNReal.ofReal_add (exp_pos _).le (sub_nonneg.mpr
        (exp_le_one_iff.mpr (by norm_num))),ENNReal.ofReal_le_one]
    have hh : 1 ≤ |t*(f-g)| := h
    have hu : exp (-((t*(f-g))^2)) ≤ exp (-1) := exp_le_exp.mpr
      (by nlinarith [sq_abs (t*(f-g))])
    linarith
  rw [indicator_of_notMem h,mul_zero,add_zero]
  exact damp_le _ _ _

theorem dampRisk_le_one (H : Measure ℝ) [IsProbabilityMeasure H] (s t g : ℝ) : dampRisk H s t g ≤
    1 := by
  unfold dampRisk
  exact (lintegral_mono fun _ => lintegral_mono fun _ => damp_le _ _ _).trans (by simp)

theorem dampRisk_add_gain_le_one (hb : 0 < b) (hs : b ≤ t*s) (hu : t*s ≤ 1) (hg : |t*g| ≤ 1) :
    dampRisk H s t g + gain H b ≤ 1 := by
  have hm := measurableSet_separated t g
  have he : observe t g (good (t*g) 1) = gaussianReal 0 1 (Icc (-1) 1) := by
    have h : good (t*g) 1 = (fun y => y-t*g) ⁻¹' Icc (-1) 1 := by
      ext y;simp [good,abs_le,add_comm]
    rw [h,observe_apply,← Measure.map_apply (by fun_prop) measurableSet_Icc,
      gaussianReal_map_sub_const,sub_self]
  let K := reverseLaw (scaleLaw H s) t
  have hh : gain H b ≤ ∫⁻ y, discount*K y (separated t g) ∂observe t g := by
    rw [gain,← he,← setLIntegral_const]
    refine le_trans ?_ (setLIntegral_le_lintegral (good (t*g) 1) _)
    exact setLIntegral_mono' (measurableSet_good _ _) fun y hy =>
      mul_le_mul' le_rfl (floorMass_le hb hs hu hg hy)
  refine (add_le_add le_rfl hh).trans ?_
  rw [dampRisk,← lintegral_add_right _ (show Measurable (fun y => discount*K y (separated t g)) from
    measurable_const.mul (K.measurable_coe hm))]
  refine le_trans (b := ∫⁻ _y, (1:ℝ≥0∞) ∂observe t g) (lintegral_mono fun y => ?_) (by simp)
  change (∫⁻ f, damp t g f ∂K y)+discount*K y (separated t g) ≤ 1
  rw [← lintegral_indicator_one hm,← lintegral_const_mul' _ _ (show discount ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_add_left (damp_measurable _ _)]
  exact (lintegral_mono (damp_add_discount_le_one t g)).trans (by simp [K])

theorem dampRisk_le (H : Measure ℝ) [IsProbabilityMeasure H] (hb : 0 < b)
    (hs : b ≤ t*s) (hu : t*s ≤ 1) (g : ℝ) :
    dampRisk H s t g ≤ ENNReal.ofReal (exp ((gain H b).toReal*((t*g)^2-1))) := by
  by_cases hg : |t*g| ≤ 1
  · have he := dampRisk_add_gain_le_one (H := H) hb hs hu hg
    have h := ENNReal.toReal_mono ENNReal.one_ne_top he
    have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (dampRisk_le_one H s t g)
    have hh := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans he)
    rw [ENNReal.toReal_add ht hh,ENNReal.toReal_one] at h
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal (le_trans (by
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := gain H b)) (sq_nonneg (t*g))])
        (add_one_le_exp _))
  refine (dampRisk_le_one H s t g).trans (ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr ?_))
  exact mul_nonneg ENNReal.toReal_nonneg (by nlinarith [lt_of_not_ge hg,sq_abs (t*g)])

end NonparametricBayes.HeavyTailedSeries
