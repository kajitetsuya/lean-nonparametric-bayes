/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LocationBounds
public import NonparametricBayes.Mixture.DensityExcess

/-! # Densities and a uniform lower bound for Gaussian mixtures
GV (2017), (9.13), p. 247 and Theorem 9.9, p. 241. A fixed
amount of mass on a bounded set and upper and lower bounds on
the variance suffice for a quadratic lower log-density bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

def normalMixturePDF (F : Measure ℝ) (v : ℝ≥0) (x : ℝ) :=
  ∫⁻ z, gaussianPDF z v x ∂F

theorem measurable_gaussianPDF_snd (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => gaussianPDF p.2 v p.1) := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

theorem measurable_normalMixturePDF (F : Measure ℝ) [SFinite F] (v : ℝ≥0) :
    Measurable (normalMixturePDF F v) :=
  (measurable_gaussianPDF_snd v).lintegral_prod_right'

theorem normalLocationLaw_eq_withDensity_volume (F : Measure ℝ) [IsProbabilityMeasure F]
    {v : ℝ≥0} (hv : 0 < v) :
    normalLocationLaw F v = volume.withDensity (normalMixturePDF F v) := by
  ext S hs
  rw [normalLocationLaw,sumLaw,Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop)),withDensity_apply _ hs]
  unfold normalMixturePDF
  rw [lintegral_lintegral_swap (f := fun x z => gaussianPDF z v x)
    (measurable_gaussianPDF_snd v).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
  have hh : (gaussianReal 0 v).map (z+·) = gaussianReal z v := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := v) z)
  have ht : (gaussianReal 0 v) ((z+·) ⁻¹' S) = ∫⁻ x in S, gaussianPDF z v x := by
    rw [← Measure.map_apply (by fun_prop) hs,hh,gaussianReal_of_var_ne_zero _ hv.ne',
      withDensity_apply _ hs]
  exact ht

theorem inv_sqrt_pi_le_gaussianPDFReal {v : ℝ≥0} (hv : (v:ℝ) ∈ Icc (1:ℝ) 2)
    {z r : ℝ} (hz : |z| ≤ r) (x : ℝ) :
    (√(4*π))⁻¹*exp (-(x^2+r^2)) ≤ gaussianPDFReal z v x := by
  have hp : 0 < (v:ℝ) := zero_lt_one.trans_le hv.1
  simp only [gaussianPDFReal]
  refine mul_le_mul (inv_anti₀ (by positivity) (sqrt_le_sqrt ?_))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_left hv.2 pi_pos.le]
  rw [le_div_iff₀ (by positivity)]
  have he : z^2 ≤ r^2 := (sq_abs z).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hz 2)
  nlinarith [mul_le_mul_of_nonneg_left hv.1 (add_nonneg (sq_nonneg x) (sq_nonneg r)),
    sq_nonneg (x+z)]

theorem ofReal_le_normalMixturePDF {F : Measure ℝ} [IsProbabilityMeasure F]
    {v : ℝ≥0} (hv : (v:ℝ) ∈ Icc (1:ℝ) 2)
    {r c : ℝ} (hc : c ≤ F.real (Icc (-r) r)) (x : ℝ) :
    ENNReal.ofReal ((c*(√(4*π))⁻¹)*exp (-(x^2+r^2))) ≤ normalMixturePDF F v x := by
  let S := Icc (-r) r
  let a := (√(4*π))⁻¹*exp (-(x^2+r^2))
  have ha : 0 < a := by unfold a; positivity
  rw [mul_assoc]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc ha.le)).trans ?_
  change ENNReal.ofReal (F.real S*a) ≤ ∫⁻ z, gaussianPDF z v x ∂F
  rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top _ _),
    mul_comm,← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_Icc (fun z hz =>
    ENNReal.ofReal_le_ofReal (inv_sqrt_pi_le_gaussianPDFReal hv (abs_le.mpr hz) x))).trans
    (setLIntegral_le_lintegral _ _)

end NonparametricBayes
