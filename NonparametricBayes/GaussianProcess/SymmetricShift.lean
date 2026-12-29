/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ShiftSeparation

/-! # Gaussian mass of symmetric sets under translation
GV (2017), Lemma 11.18, p. 318. The comparison uses the
exponential tilt in both directions and is valid even for
degenerate Gaussian laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem centered_symmetric_eq (hc : (∫ x, x ∂μ) = 0) :
    μ.map (fun x => -x) = μ := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.measurable measurable_neg]
  have he : L ∘ (fun x => -x) = (fun t : ℝ => -t) ∘ L := by
    ext x
    simp
  rw [he,← Measure.map_map measurable_neg L.measurable,IsGaussian.map_eq_gaussianReal L,
    IsGaussian.integral_dual L,hc,map_zero,gaussianReal_map_neg,neg_zero]

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem ofReal_le_tiltWeight (μ : Measure E) (L : StrongDual ℝ E) (x : E) :
    ENNReal.ofReal (exp (-(dualSize μ L^2/2))) + ENNReal.ofReal (exp (-(dualSize μ L^2/2))) ≤
      tiltWeight μ L x + tiltWeight μ L (-x) := by
  unfold tiltWeight
  rw [map_neg,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_sub,exp_sub,exp_neg (dualSize μ L^2/2)]
  have hh : 2 ≤ exp (L x)+exp (-L x) := by
    linarith [add_one_le_exp (L x),add_one_le_exp (-L x)]
  rw [← add_div,div_eq_mul_inv (_+_)]
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (exp (dualSize μ L^2/2))⁻¹)]

theorem ofReal_le_measure_normalTilt (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E)
    {S : Set E} (hs : MeasurableSet S) (hsym : ∀ x, -x ∈ S ↔ x ∈ S) :
    ENNReal.ofReal (exp (-(dualSize μ L^2/2))) * μ S ≤ normalTilt μ L S := by
  have hm := measurable_tiltWeight μ L
  have he : (∫⁻ x in S, tiltWeight μ L (-x) ∂μ) = ∫⁻ x in S, tiltWeight μ L x ∂μ := by
    have hv := lintegral_map (hm.indicator hs) (show Measurable (fun x : E => -x) from measurable_neg) (μ := μ)
    rw [centered_symmetric_eq hc,lintegral_indicator hs] at hv
    rw [hv,← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ S <;> simp [hsym,h]
  have hv := lintegral_mono (μ := μ.restrict S) (ofReal_le_tiltWeight μ L)
  rw [lintegral_const,Measure.restrict_apply_univ,add_mul,lintegral_add_left hm,he,
    ← withDensity_apply _ hs] at hv
  by_contra! hn
  exact hv.not_gt (ENNReal.add_lt_add hn hn)

theorem le_shifted_ball (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) (r : ℝ) :
    ENNReal.ofReal (exp (-(dualSize μ L^2/2))) * μ (ball 0 r) ≤
      μ (ball (covDirection μ L) r) := by
  have ht := ofReal_le_measure_normalTilt hc ((-1:ℝ) • L) (S := ball 0 r) measurableSet_ball
    (fun x => by simp [mem_ball])
  rw [dualSize_smul,abs_neg,abs_one,one_mul,normalTilt_map hc,
    Measure.map_apply (by fun_prop) measurableSet_ball,covDirection_smul,neg_one_smul] at ht
  refine ht.trans_eq (congrArg μ ?_)
  ext x
  simp only [mem_preimage,mem_ball,sub_zero,← sub_eq_add_neg,dist_eq_norm]

end NonparametricBayes
