/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveAdaptation
public import NonparametricBayes.Contraction.NullPrior
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Measurable regularity sets of full prior probability
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3 and (B.3), PDF pp. 10 and 29. A weighted
coefficient sum gives an almost sure regularity witness of order
β/2. The full moment, including a noninteger q, is used here.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_waveData

def rescaleWave (d : ℝ) (f : Wave → ℝ) (i : Wave) :=
  waveFreq i ^ (1/2+d) * f i

def regularSet (d : ℝ) := {f : Wave → ℝ | ∃ m : ℕ, RegularWave f d m}

theorem measurableSet_regularSet (d : ℝ) : MeasurableSet (regularSet d) := by
  simp only [regularSet,RegularWave,Nat.cast_nonneg,true_and,ofPred_exists,ofPred_forall]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem mem_regularSet_of_power {q d : ℝ} (hq : 1 ≤ q) {f : Wave → ℝ}
    (hf : seriesPower q (rescaleWave d f) ≠ ∞) : f ∈ regularSet d := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((seriesPower q (rescaleWave d f)).toReal + 1)
  refine ⟨m,Nat.cast_nonneg _,fun i => ?_⟩
  have hl : |rescaleWave d f i|^q ≤ (seriesPower q (rescaleWave d f)).toReal := by
    have he := ENNReal.toReal_mono hf
      (le_tsum (f := fun i => ENNReal.ofReal (|rescaleWave d f i|^q)) i)
    rwa [ENNReal.toReal_ofReal (by positivity)] at he
  have hu : |rescaleWave d f i| ≤ m := by
    rcases le_total |rescaleWave d f i| 1 with h|h
    · linarith [ENNReal.toReal_nonneg (a := seriesPower q (rescaleWave d f))]
    have he := rpow_le_rpow_of_exponent_le h hq
    rw [rpow_one] at he
    linarith
  have hp := zero_lt_one.trans_le (wave_ge i)
  rw [rescaleWave,abs_mul,abs_of_pos (by positivity : 0 < waveFreq i ^ (1/2+d))] at hu
  rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hu

theorem scale_rescale_power_eq (H : Measure ℝ) [IsProbabilityMeasure H] {q : ℝ} (hq : 0 < q)
    (s : Wave → ℝ) (d : ℝ) :
    (∫⁻ f, seriesPower q (rescaleWave d f) ∂Measure.infinitePi (productPrior H s)) =
      seriesPower q (rescaleWave d s) * moment H q := by
  let W := fun i => waveFreq i ^ (1/2+d)
  let F (i : Wave) (z : ℝ) := ENNReal.ofReal (|W i*z|^q)
  have hm (i) : Measurable (F i) := by unfold F;fun_prop
  change (∫⁻ f, ∑' i, F i (f i) ∂Measure.infinitePi (productPrior H s)) =
    (∑' i, ENNReal.ofReal (|rescaleWave d s i|^q)) * moment H q
  rw [lintegral_tsum (f := fun i (f : Wave → ℝ) => F i (f i))
    (fun i => ((hm i).comp (measurable_pi_apply i)).aemeasurable),← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  refine ((measurePreserving_eval_infinitePi (productPrior H s) i).lintegral_comp (hm i)).trans ?_
  rw [← scale_moment_eq H _ hq.le]
  unfold productPrior scaleLaw
  rw [lintegral_map (hm i) (by fun_prop),lintegral_map (by fun_prop) (by fun_prop)]
  exact lintegral_congr fun z => by simp only [F,rescaleWave,W,mul_assoc]

theorem ae_mem_regularSet {H : Measure ℝ} [IsProbabilityMeasure H] {β q : ℝ}
    (hb : 0 < β) (hq : 1 ≤ q) (hm : moment H q ≠ ∞) {s : ℕ → Wave → ℝ}
    (hs : Fits waveFreq s (β+1/q)) (n : ℕ) :
    ∀ᵐ f ∂Measure.infinitePi (productPrior H (s n)), f ∈ regularSet (β/2) := by
  obtain ⟨B,hu⟩ := hs.2
  have hq' : 0 < q := by linarith
  have ha : 1 < (β/2+1/q)*q := by rw [add_mul,one_div,inv_mul_cancel₀ hq'.ne'];nlinarith
  have hp : seriesPower q (rescaleWave (β/2) (s n)) ≠ ∞ := by
    refine wave_decay_ne_top hq' ha zero_le_one (firstAbove B) fun i hi => ?_
    have hx := zero_lt_one.trans_le (wave_ge i)
    rw [rescaleWave,abs_mul,one_mul,abs_of_pos (by positivity : 0 < waveFreq i ^ (1/2+β/2))]
    refine (mul_le_mul_of_nonneg_left (hu n i ((lt_dyad B).le.trans (dyad_mono hi)))
      (by positivity : 0 ≤ waveFreq i ^ (1/2+β/2))).trans_eq ?_
    rw [← rpow_add hx];congr 1;ring
  have he : Measurable (fun f => seriesPower q (rescaleWave (β/2) f)) := by
    unfold seriesPower rescaleWave
    exact Measurable.tsum fun _ => by fun_prop
  refine (ae_lt_top he ?_).mono fun _ h => mem_regularSet_of_power hq h.ne
  rw [scale_rescale_power_eq H hq']
  exact ENNReal.mul_ne_top hp hm

end NonparametricBayes.HeavyTailedSeries
