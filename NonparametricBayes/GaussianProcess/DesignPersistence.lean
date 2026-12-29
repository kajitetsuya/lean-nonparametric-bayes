/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SingleDesign
public import NonparametricBayes.Contraction.Rates

/-! # Persistent posterior probability under the true experiment
GV (2017), Theorem 11.23, p. 323. Truth is zero signal and
standard deviation 3/2. Every positive-mass bounded signal region
has posterior probability bounded away from zero on a data event
of fixed positive probability, uniformly over sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

attribute [local instance] isMarkovKernel_singleExperiment isProbabilityMeasure_designPrior
    isProbabilityMeasure_designScale

theorem normal_ball_positive (m x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < gaussianReal m v (ball x r) := by
  by_contra! he
  exact (measure_ball_pos volume x hr).ne'
    (gaussianReal_absolutelyContinuous' m hv (le_bot_iff.mp he))

def designEventMass := gaussianReal 0 (fixedNoiseVariance (3/2)) (ball 0 1)

theorem designEventMass_pos : 0 < designEventMass := by
  have hv : fixedNoiseVariance (3/2) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos (by norm_num : (0:ℝ) < 3/2)).ne'
  exact normal_ball_positive _ _ hv zero_lt_one

theorem designEventMass_le (n : ℕ) :
    designEventMass ≤ designTruth n {p | |p.1| ≤ 1} := by
  have h : designTruth n (ball 0 1 ×ˢ univ) = designEventMass := by
    rw [designTruth,singleExperiment_eq,Measure.prod_prod,measure_univ,mul_one,designEventMass]
  refine h.symm.trans_le (measure_mono ?_)
  intro p hp
  simpa [mem_ball,Real.dist_eq] using (mem_ball.mp hp.1).le

theorem design_observation_floor_le {n : ℕ}
    {R : Kernel (ℝ × (Fin n → ℝ)) (ℝ × ℝ)} [IsMarkovKernel R]
    (hR : IsPosterior designPrior (singleExperiment n) R)
    {A : Set ℝ} (ha : MeasurableSet A) {B : ℝ} (hb : ∀ z ∈ A, |z| ≤ B) :
    designEventMass ≤ designTruth n
      {p | singleFloor B * gaussianReal 0 1 A ≤ R p (A ×ˢ univ)} := by
  refine (designEventMass_le n).trans
    (IsPosterior.single_observation_le (γ := gaussianReal 0 1) (ν := designScale)
      hR (absolutelyContinuous_designTruth n) ?_ ha hb)
  filter_upwards [ae_designScale_mem_Icc] with s hs
  refine ⟨fixedNoiseVariance s,normalProduct (fun _ : Fin n => 0) (fun _ => fixedNoiseVariance s),
    ?_,inferInstance,fun z => singleExperiment_eq n z s⟩
  change (1:ℝ) ≤ s^2
  nlinarith [hs.1]

theorem not_rejects_design_rejected
    {R : ∀ n : ℕ, Kernel (ℝ × (Fin n → ℝ)) (ℝ × ℝ)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior designPrior (singleExperiment n) (R n))
    {A : ℕ → Set (ℝ × ℝ)} {x r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ball x r ×ˢ univ ⊆ A n) :
    ¬ Rejects atTop designTruth R A := by
  let B := |x|+r
  have hb : ∀ z ∈ ball x r, |z| ≤ B := by
    intro z hz
    have hd := mem_ball.mp hz
    rw [Real.dist_eq] at hd
    have ht := abs_sub_le z x 0
    simp only [sub_zero] at ht
    unfold B
    linarith
  let p := singleFloor B * gaussianReal 0 1 (ball x r)
  have hp : 0 < p := ENNReal.mul_pos (singleFloor_pos B).ne'
    (normal_ball_positive _ _ one_ne_zero hr).ne'
  have hf : p < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  intro ht
  apply designEventMass_pos.not_ge
  refine ge_of_tendsto (ht p hp hf) ?_
  filter_upwards [h] with n hn
  exact (design_observation_floor_le (hR n) measurableSet_ball hb).trans
    (measure_mono fun y hy => le_trans hy (measure_mono hn))

end NonparametricBayes
