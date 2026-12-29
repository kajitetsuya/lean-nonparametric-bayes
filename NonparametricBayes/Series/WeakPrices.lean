/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinateTail
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Likelihood and tail prices on growing coordinate windows
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. The same summable envelope covers
the first n coordinates and the infinite remainder, with arbitrary
positive slack in the decay exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw
  isProbabilityMeasure_productPrior isMarkovKernel_productUpdate isMarkovKernel_dataLaw

theorem tendsto_tsum_ofReal_weakPrice {I : Type*} {δ : ℝ} (hd : 0 < δ) (k : I → ℝ)
    (hk : ∀ i, 1 ≤ k i) (hs : Summable (fun i => weakPrice δ (k i))) :
    Tendsto (fun n : ℕ => ∑' i, ENNReal.ofReal (weakPrice δ (max n (k i)))) atTop (𝓝 0) := by
  let f := fun (n : ℕ) i => weakPrice δ (max n (k i))
  have hb (n i) : ‖f n i‖ ≤ weakPrice δ (k i) := by
    have hi := zero_lt_one.trans_le (hk i)
    have hp : 0 < max (n:ℝ) (k i) := hi.trans_le (le_max_right _ _)
    unfold f weakPrice
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_le_rpow_of_nonpos hi (le_max_right _ _) (by linarith)
  have he (i) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ => max (n:ℝ) (k i)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < 1+δ)).comp hm
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ))
    hs he (.of_forall hb)
  simp only [tsum_zero] at h
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr fun n => ?_
  exact ENNReal.ofReal_tsum_of_nonneg (fun i =>
    rpow_nonneg (le_trans (zero_le_one.trans (hk i)) (le_max_right _ _)) _)
    (hs.of_norm_bounded (hb n))

theorem summable_weakPrice {δ : ℝ} (hd : 0 < δ) : Summable (fun i => weakPrice δ (freq i)) := by
  have h := (summable_nat_rpow.mpr (by linarith : -(1+δ) < -1)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ hi => Nat.add_right_cancel hi)
  simpa [Function.comp_def,freq,weakPrice] using h

theorem lintegral_observe_le_ofReal_weakPrice {H : Measure ℝ} [IsProbabilityMeasure H]
    {x t s g R : ℝ} (hx : 1 ≤ x)
    (hl : Resolves H t s g (noiseRadius x) R (2*log x)) :
    (∫⁻ y, reverseLaw (scaleLaw H s) t y (miss t g R) ∂observe t g) ≤
      3*ENNReal.ofReal (weakPrice (1/4) x) := by
  obtain ⟨hr,b,z,W,he,hm,hs⟩ := hl
  refine (lintegral_observe_le_noiseCost_add _ _ (show 0 ≤ noiseRadius x from sqrt_nonneg _)
    (fun _ hy => scaled_head_le hy hr he hm hs)).trans ?_
  have hn := log_nonneg hx
  have hp : 0 < x := by linarith
  rw [noiseCost,noiseRadius_sq hx,weakPrice,rpow_def_of_pos hp,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  have h : exp (-(2*log x)) ≤ exp (log x * -(1+1/4)) := exp_le_exp.mpr (by linarith)
  rw [show -(5*log x/2)/2 = log x * -(1+1/4) by ring]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem lintegral_dataLaw_le_card {I : Type*} [Countable I] {H : Measure ℝ} [IsProbabilityMeasure H]
    {t s g : I → ℝ} {x R : ℝ} (hx : 1 ≤ x) (J : Finset I)
    (h : ∀ i ∈ J, Resolves H (t i) (s i) (g i) (noiseRadius x) R (2*log x)) :
    (∫⁻ y, productUpdate (productPrior H s) t y
      (exceptions J (fun i => miss (t i) (g i) R)) ∂dataLaw t g) ≤
      J.card * (3*ENNReal.ofReal (weakPrice (1/4) x)) := by
  refine (lintegral_dataLaw_le_tsum_indicator _ _ (fun _ => measurableSet_miss _ _ _)
    (fun _ => 3*ENNReal.ofReal (weakPrice (1/4) x)) (fun i hi =>
      lintegral_observe_le_ofReal_weakPrice hx (h i hi))).trans_eq ?_
  rw [tsum_eq_sum (s := J) (fun i hi => indicator_of_notMem hi _)]
  rw [Finset.sum_congr rfl (fun i hi => indicator_of_mem (show i ∈ (↑J : Set I) from hi) _)]
  simp [nsmul_eq_mul]

end NonparametricBayes.HeavyTailedSeries
