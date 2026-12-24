/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ShiftCost

/-! # Shifted small-ball exponents under the centered ball comparison
GV (2017), Proposition 11.19, p. 319. Isolate the role of
Anderson's inequality in the upper probability bound and use
an exponential tilt for every continuous linear functional.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {w : E} {r : ℝ}

def CenteredBallMax (μ : Measure E) :=
  ∀ r : ℝ, 0 < r → ∀ x, μ (ball x r) ≤ μ (ball 0 r)

omit [NormedSpace ℝ E] [BorelSpace E] [CompleteSpace E] [IsGaussian μ] in
theorem CenteredBallMax.positive [IsProbabilityMeasure μ] (h : CenteredBallMax μ) (hr : 0 < r) :
    0 < μ (ball 0 r) := by
  by_contra! hz
  have he : (⋃ n, ball (TopologicalSpace.denseSeq E n) r) = univ := by
    ext x
    exact iff_of_true (mem_iUnion.mpr ((TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x hr))
      (mem_univ _)
  have hh := measure_iUnion_null (μ := μ) (s := fun n => ball (TopologicalSpace.denseSeq E n) r)
    (fun n => le_bot_iff.mp ((h r hr _).trans hz))
  rw [he,measure_univ] at hh
  exact one_ne_zero hh

theorem shifted_ball_pos (hc : (∫ x, x ∂μ) = 0) (h : CenteredBallMax μ)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    0 < μ (ball w r) := by
  have ht := shift_lower hc hw (half_pos hr)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    (h.positive (half_pos hr)).ne') ht

theorem ball_tilt_upper (hc : (∫ x, x ∂μ) = 0) (h : CenteredBallMax μ) (hr : 0 < r)
    (w : E) (L : StrongDual ℝ E) :
    ENNReal.ofReal (exp (L w-r*‖L‖-dualSize μ L^2/2))*μ (ball w r) ≤ μ (ball 0 r) := by
  have hu : normalTilt μ L (ball w r) = μ (ball (w-covDirection μ L) r) := by
    rw [normalTilt_map hc,Measure.map_apply (by fun_prop) measurableSet_ball]
    refine congrArg μ ?_
    ext x
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_sub_eq_add_sub]
  refine le_trans ?_ (hu.trans_le (h r hr _))
  rw [normalTilt,withDensity_apply _ measurableSet_ball,← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun x hx =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have hd := (L.le_opNorm (w-x)).trans (mul_le_mul_of_nonneg_left
    (show ‖w-x‖ ≤ r by rw [← dist_eq_norm,dist_comm];exact (mem_ball.mp hx).le) (norm_nonneg _))
  rw [map_sub,Real.norm_eq_abs] at hd
  linarith [le_abs_self (L w-L x)]

theorem log_ball_comparison {s t : ℝ≥0∞} {x : ℝ} (hs : 0 < s) (hf : s ≠ ∞)
    (ht : t ≠ ∞) (h : ENNReal.ofReal (exp x)*s ≤ t) :
    x+log s.toReal ≤ log t.toReal := by
  have hm := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at hm
  have hp := ENNReal.toReal_pos hs.ne' hf
  have hl := log_le_log (mul_pos (exp_pos _) hp) hm
  rwa [log_mul (exp_pos _).ne' hp.ne',log_exp] at hl

theorem shifted_ball_exponent (hc : (∫ x, x ∂μ) = 0) (h : CenteredBallMax μ)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    gaussianConcentration μ w r ≤ -log (μ.real (ball w r)) ∧
      -log (μ.real (ball w r)) ≤ gaussianConcentration μ w (r/2) := by
  simp only [gaussianConcentration,measureReal_def]
  constructor
  · rw [sub_le_iff_le_add,decentering_dual hc hw hr]
    intro L
    have hh := log_ball_comparison (shifted_ball_pos hc h hw hr)
      (measure_ne_top _ _) (measure_ne_top _ _) (ball_tilt_upper hc h hr w L)
    linarith
  have ht := shift_lower hc hw (half_pos hr)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hh := log_ball_comparison (h.positive (half_pos hr))
    (measure_ne_top _ _) (measure_ne_top _ _) ht
  linarith

end NonparametricBayes
