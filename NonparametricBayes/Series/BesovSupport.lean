/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovZones

/-! # A common domain of convergent synthesis and finite energy
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11. The prior only needs the weak tail
bound. Outside a finite set of indices, the draw is bounded by
the inverse squared frequency almost surely.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_sample isMarkovKernel_posterior

def boundedSeries (f : Coeff) :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ i, |f i| ≤ M*weakPrice 1 (frequency i)

theorem weakPrice_one (i) : weakPrice 1 (frequency i) = ((frequency i)^2)⁻¹ := by
  rw [weakPrice,show -(1+1:ℝ) = -2 by norm_num,
    rpow_neg (zero_le_one.trans (freq_ge _)),rpow_two]

theorem weakPrice_pos (i) : 0 < weakPrice 1 (frequency i) := by
  rw [weakPrice_one]
  have h := zero_lt_one.trans_le (freq_ge i)
  positivity

theorem ae_boundedSeries_prior_domain {H : Measure ℝ} [IsProbabilityMeasure H] {A : ℝ}
    (hh : WeakTail H A) :
    ∀ᵐ f ∂Measure.infinitePi (productPrior H scale), boundedSeries f := by
  let v := fun i => weakPrice 1 (frequency i)
  let U (i : Index) : Set Coeff := (fun f : Coeff => f i) ⁻¹' exceed (v i)
  let P := Measure.infinitePi (productPrior H scale)
  obtain ⟨B,hB,h₀⟩ :=
      ((eventually_abs_scale_le_frequency_rpow 4).and (eventually_ge_atTop 1)).exists
  let F := fun i => if i ∈ lowSet B then (1:ℝ≥0∞) else 0
  have hF : (∑' i, F i) ≠ ∞ := by
    rw [tsum_eq_sum (s := lowSet B) (fun i hi => by simp [F,hi])]
    exact ENNReal.sum_ne_top.mpr fun _ hi => by simp [F,hi]
  have hc : (∑' i, P (U i)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF,
      (prices_summable.mul_left A).tsum_ofReal_ne_top⟩) ?_
    rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    by_cases hi : i ∈ lowSet B
    · exact prob_le_one.trans ((show (1:ℝ≥0∞) = F i from (ite_eq_left hi).symm).le.trans le_self_add)
    have hp := zero_lt_one.trans_le (freq_ge i)
    have ht : |scale i| ≤ v i * v i := by
      refine (hB i (lt_of_not_ge (mt (low_iff h₀ i).mpr hi))).trans_eq ?_
      unfold v weakPrice
      rw [← rpow_add hp]
      norm_num
    have hm : MeasurePreserving (Function.eval i) P (scaleLaw H (scale i)) :=
      measurePreserving_eval_infinitePi (productPrior H scale) i
    refine (hm.measure_preimage (measurableSet_exceed _).nullMeasurableSet).trans_le
      ((hh.measure_scaleLaw_exceed_le _ (weakPrice_pos i)).trans (le_trans ?_ le_add_self))
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (weakPrice_pos i)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hh.1)).trans_eq (by rw [mul_assoc])
  filter_upwards [ae_finite_setOfPred_mem hc] with f hf
  obtain ⟨K,hK⟩ := (hf.image (fun i => |f i|/v i)).bddAbove
  refine ⟨max K 1,le_max_right _ _,fun i => ?_⟩
  by_cases hi : f ∈ U i
  · exact (div_le_iff₀ (weakPrice_pos i)).mp ((hK (mem_image_of_mem _ hi)).trans (le_max_left _ _))
  exact le_trans (le_of_not_gt (show ¬ v i < |f i| from hi))
    (le_mul_of_one_le_left (weakPrice_pos i).le (le_max_right _ _))

theorem boundedSeries.seriesPower_ne_top {f : Coeff} (hf : boundedSeries f) :
    seriesPower 2 f ≠ ∞ := by
  obtain ⟨M,_,h⟩ := hf
  refine ne_top_of_le_ne_top (prices_summable.mul_left (M^2)).tsum_ofReal_ne_top
    (tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_)
  have hu : weakPrice 1 (frequency i) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (freq_ge i) (by norm_num)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [mul_pow] at hb
  rw [rpow_two]
  exact hb.trans (mul_le_mul_of_nonneg_left (by nlinarith [weakPrice_pos i]) (sq_nonneg _))

theorem boundedSeries.summable_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : Option Wave → E} {P C : ℝ} {f : Coeff}
    (hf : boundedSeries f) (hψ : Synthesis ψ P C) (hp : 0 < P) : Summable (level ψ f) := by
  obtain ⟨M,hM,h⟩ := hf
  have hm := zero_le_one.trans hM
  refine ((dyad_summable (by norm_num : (0:ℝ) < 3/2)).mul_left (C*M)).of_norm_bounded fun l => ?_
  have hx := zero_lt_one.trans_le (dyad_ge l)
  refine (hψ.norm_level_le_sqrt_dyad hp l
      (mul_nonneg hm (weakPrice_pos (some ⟨l,⟨0,by positivity⟩⟩)).le)
    (fun i => h (some ⟨l,i⟩))).trans_eq ?_
  change C*(M*dyad l^(-(1+1:ℝ)))*√(dyad l) = _
  rw [sqrt_eq_rpow,← mul_assoc C M,mul_assoc (C*M),← rpow_add hx]
  norm_num

end NonparametricBayes.BesovSeries
