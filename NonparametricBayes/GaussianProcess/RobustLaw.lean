/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RobustWitness
public import NonparametricBayes.GaussianProcess.GaussianProjection
public import NonparametricBayes.GaussianProcess.RandomDesign
public import NonparametricBayes.Fractional.FractionalWeight

/-! # Exact score moments in standardized random-design regression
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorem 1 and (112). Integrate over the innovation first, then
average over the design before taking a logarithm. The divergence
orientation puts the candidate in the numerator.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open Hellinger

theorem normal_eq (a b : ℝ) :
    (∫⁻ z, ENNReal.ofReal (exp (normalScore a z+b)) ∂gaussianReal 0 1) =
      ENNReal.ofReal (exp b) := by
  have h (z) : ENNReal.ofReal (exp (normalScore a z+b)) =
      ENNReal.ofReal (exp (b-a^2/2))*ENNReal.ofReal (exp (a*z)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,normalScore]
    congr 2;ring
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normal_mgf_lintegral,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  push_cast
  congr 2;ring

theorem normal_shift_score_eq (a d : ℝ) :
    (∫⁻ z, ENNReal.ofReal (exp (score a d z)) ∂gaussianReal 0 1) =
      ENNReal.ofReal (exp (-(a*(1-a)*d^2/2))) := by
  have he (z) : score a d z = normalScore (a*d) z + -(a*(1-a)*d^2/2) := by
    unfold score normalScore;ring
  simp_rw [he]
  exact normal_eq _ _

theorem gaussian_power_eq (a f s : ℝ) :
    (∫⁻ y, powerWeight ((gaussianReal f 1).rnDeriv (gaussianReal s 1) y) a
      ∂gaussianReal s 1) = ENNReal.ofReal (exp (-(a*(1-a)*(f-s)^2/2))) := by
  have h := absolutelyContinuous_gaussianReal f s (one_ne_zero) (one_ne_zero)
  have h' := absolutelyContinuous_gaussianReal s f (one_ne_zero) (one_ne_zero)
  have he : (gaussianReal 0 1).map (s + ·) = gaussianReal s 1 := by
    simpa using gaussianReal_map_const_add (μ := 0) (v := 1) s
  have hs : (∫⁻ y, ENNReal.ofReal (exp (score a (f-s) (y-s))) ∂gaussianReal s 1) =
      ENNReal.ofReal (exp (-(a*(1-a)*(f-s)^2/2))) := by
    rw [← he,lintegral_map (by unfold score;fun_prop) (by fun_prop)]
    simp only [add_sub_cancel_left]
    exact normal_shift_score_eq _ _
  refine (lintegral_congr_ae ?_).trans hs
  filter_upwards [h'.ae_le (llr_gaussianReal_ae_eq_normalKL f s one_ne_zero one_ne_zero),
    h'.ae_le (Measure.rnDeriv_pos h),Measure.rnDeriv_lt_top (gaussianReal f 1)
      (gaussianReal s 1)] with y hy hz ht
  unfold powerWeight
  rw [rpow_def_of_pos (ENNReal.toReal_pos hz.ne' ht.ne)]
  unfold llr at hy
  rw [hy]
  unfold normalKL quadraticNoise score
  push_cast
  rw [div_one (1:ℝ),log_one]
  congr 2
  ring

variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {s f : X → ℝ}

/-- The law of a design point from `G` with an independent standard normal innovation. -/
def cleanLaw (G : Measure X) := G.prod (gaussianReal 0 1)

theorem isProbabilityMeasure_cleanLaw (G : Measure X) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (cleanLaw G) := by unfold cleanLaw;infer_instance

/-- The exponential moment of the clean score of `f` at weight `a`, under the clean law. -/
def transform (G : Measure X) (s f : X → ℝ) (a : ℝ) :=
  ∫⁻ z, ENNReal.ofReal (exp (score a (f z.1-s z.1) z.2)) ∂cleanLaw G

theorem transform_eq_ofReal_hellingerTransform (hs : Measurable s) (hf : Measurable f) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) :
    transform G s f a = ENNReal.ofReal
      (hellingerTransform (regressionLaw G hf 1) (regressionLaw G hs 1) a) := by
  rw [← lintegral_eq_ofReal_hellingerTransform _ _ ha]
  unfold regressionLaw
  rw [lintegral_compProd_eq_lintegral _ _ _ (f := fun u => ENNReal.ofReal (u.toReal^a))
    (by fun_prop)]
  rw [transform,cleanLaw,lintegral_prod _ (by unfold score;fun_prop)]
  apply lintegral_congr
  intro z
  exact (normal_shift_score_eq _ _).trans (gaussian_power_eq a (f z) (s z)).symm

end NonparametricBayes.RobustRegression
