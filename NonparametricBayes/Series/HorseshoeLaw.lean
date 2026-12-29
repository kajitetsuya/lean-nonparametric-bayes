/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CauchyPrices

/-! # Normal scale mixtures with a half-Cauchy local scale
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equation (7), PDF p. 5. At coefficient multiplier r the
conditional variance is r²λ². The signed Cauchy representation
has the same law because the Gaussian is centered.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def horse : Measure ℝ :=
  ((gaussianReal 0 1).prod cauchy).map fun z => z.1*z.2

theorem isProbabilityMeasure_horse : IsProbabilityMeasure horse := by
  constructor
  rw [horse,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

attribute [local instance] isProbabilityMeasure_horse

def halfCauchy := cauchy.map (fun z => |z|)

theorem isProbabilityMeasure_halfCauchy : IsProbabilityMeasure halfCauchy := by
  constructor
  rw [halfCauchy,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

theorem measure_horse_eq {S : Set ℝ} (hs : MeasurableSet S) :
    horse S = ∫⁻ z, scaleLaw cauchy z S ∂gaussianReal 0 1 := by
  rw [horse,Measure.map_apply (by fun_prop) hs,Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun z => ?_
  rw [scaleLaw,Measure.map_apply (by fun_prop) hs]
  rfl

theorem measure_scaleLaw_eq_lintegral_halfCauchy {S : Set ℝ} (hs : MeasurableSet S) (r : ℝ) :
    scaleLaw horse r S =
      ∫⁻ a, gaussianReal 0 (⟨(r*a)^2,sq_nonneg _⟩ : ℝ≥0) S ∂halfCauchy := by
  let t := fun a : ℝ => (⟨(r*a)^2,sq_nonneg _⟩ : ℝ≥0)
  have ht : Measurable t := by
    unfold t
    fun_prop
  have hm : Measurable (fun a => gaussianReal 0 (t a) S) :=
    (normalKernel measurable_const ht).measurable_coe hs
  rw [scaleLaw,Measure.map_apply (by fun_prop) hs,horse,Measure.map_apply (by fun_prop)
    (hs.preimage (by fun_prop)),Measure.prod_apply_symm
      ((hs.preimage (by fun_prop)).preimage (by fun_prop)),halfCauchy,
      lintegral_map (show Measurable (fun a => gaussianReal 0
        (⟨(r*a)^2,sq_nonneg _⟩ : ℝ≥0) S) from hm) (by fun_prop)]
  refine lintegral_congr fun a => ?_
  have he : (fun z : ℝ => (z,a)) ⁻¹' ((fun z : ℝ × ℝ => z.1*z.2) ⁻¹'
      ((fun x => r*x) ⁻¹' S)) = (fun z => r*a*z) ⁻¹' S := by
    ext z
    simp only [mem_preimage]
    rw [show r*(z*a) = r*a*z by ring]
  have hh : t |a| = t a := by
    apply NNReal.eq
    change (r*|a|)^2 = (r*a)^2
    rw [mul_pow,sq_abs,mul_pow]
  change _ = gaussianReal 0 (t |a|) S
  rw [he,← Measure.map_apply (by fun_prop) hs,gaussianReal_map_const_mul,
    mul_zero,mul_one,hh]
  rfl

theorem weakTail_horse : WeakTail horse 2 := by
  refine ⟨by norm_num,fun u hu => ?_⟩
  rw [measure_horse_eq (measurableSet_exceed u)]
  have he (z : ℝ) : scaleLaw cauchy z (exceed u) ≤
      ENNReal.ofReal (1/u)*(1+ENNReal.ofReal (z^2)) := by
    refine (weakTail_cauchy.measure_scaleLaw_exceed_le z hu).trans ?_
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hu]
    nlinarith [sq_nonneg (|z|-1),sq_abs z]
  refine (lintegral_mono he).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
    lintegral_one,measure_univ,← ofReal_integral_eq_lintegral_ofReal
      (normal_pow_integrable 0 1 2) (ae_of_all _ fun _ => sq_nonneg _),
    normal_second_eq,NNReal.coe_one,ENNReal.ofReal_one,one_add_one_eq_two,
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NonparametricBayes.HeavyTailedSeries
