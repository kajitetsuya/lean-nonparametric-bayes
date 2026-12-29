/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianFeatures
public import NonparametricBayes.Contraction.LogLaw
public import NonparametricBayes.GaussianProcess.NormalFourth

/-! # Continuous sample paths from independent Gaussian coefficients
GV (2017), Theorem 11.57, p. 345. A single measurable event
of probability one gives convergence at every real argument.
All exceptional sequences are assigned the zero path.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

def featureLaw := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

theorem isProbabilityMeasure_featureLaw : IsProbabilityMeasure featureLaw := by
  unfold featureLaw
  infer_instance

attribute [local instance] isProbabilityMeasure_featureLaw

theorem measurableSet_featurePaths : MeasurableSet featurePaths := by
  have he : featurePaths = ⋃ m : ℕ, ⋂ j ≥ m, {z : ℕ → ℝ | |z j| ≤ 2^j} := by
    ext z
    simp only [featurePaths,mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

theorem normal_coefficient_tail_le (j : ℕ) :
    gaussianReal 0 1 {x | 2^j < |x|} ≤ ENNReal.ofReal ((1/4:ℝ)^j) := by
  let γ := gaussianReal 0 1
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg x)
    (normal_pow_integrable 0 1 2) (((2:ℝ)^j)^2)
  rw [normal_second_eq,NNReal.coe_one] at h
  have he : γ.real {x | (2^j)^2 ≤ x^2} ≤ (1/4:ℝ)^j := by
    apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^j)^2 by positivity)
    refine h.trans_eq ?_
    rw [← pow_mul,mul_comm j,pow_mul,← mul_pow]
    norm_num
  have hs : {x : ℝ | 2^j < |x|} ⊆ {x | (2^j)^2 ≤ x^2} := by
    intro x hx
    change (2:ℝ)^j < |x| at hx
    exact (pow_le_pow_left₀ (by positivity) hx.le 2).trans_eq (sq_abs _)
  exact (measure_mono hs).trans
    ((ENNReal.ofReal_toReal (measure_ne_top γ _)).symm.trans_le (ENNReal.ofReal_le_ofReal he))

theorem ae_mem_featurePaths : ∀ᵐ z ∂featureLaw, z ∈ featurePaths := by
  have ht : ∀ᵐ z ∂featureLaw, ∀ᶠ j : ℕ in atTop, z j ∉ {x : ℝ | 2^j < |x|} := by
    apply ae_eventually_notMem (s := fun j => Function.eval j ⁻¹' {x : ℝ | 2^j < |x|})
    have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    refine ne_top_of_le_ne_top h.tsum_ofReal_lt_top.ne (tsum_le_tsum fun j => ?_)
    have he : MeasurePreserving (Function.eval j) featureLaw (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j
    exact (he.measure_preimage
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet).trans_le
        (normal_coefficient_tail_le j)
  exact ht.mono fun _ hz => hz.mono fun _ hh => le_of_not_gt hh

def stationaryDraw (x : ℝ) (z : ℕ → ℝ) :=
  featurePaths.indicator (fun w => featureDraw w x) z

theorem continuous_stationaryDraw (z : ℕ → ℝ) :
    Continuous (fun x => stationaryDraw x z) := by
  by_cases hz : z ∈ featurePaths
  · simp only [stationaryDraw,indicator_of_mem hz]
    exact featureDraw_continuous hz
  simp only [stationaryDraw,indicator_of_notMem hz]
  exact continuous_const

theorem measurable_stationaryDraw (x : ℝ) : Measurable (stationaryDraw x) := by
  refine Measurable.indicator ?_ measurableSet_featurePaths
  unfold featureDraw
  exact Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply j)

theorem measurable_uncurry_stationaryDraw :
    Measurable (Function.uncurry stationaryDraw) :=
  measurable_uncurry_of_continuous_of_measurable continuous_stationaryDraw measurable_stationaryDraw

end NonparametricBayes
