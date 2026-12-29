/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockIteration

/-! # Passing from block inequalities to variance ratios
GV (2017), Theorem 12.17(iv), pp. 386–387. The finite exceptional contribution vanishes as the noise falls. A fixed nonzero coefficient bounds the denominator from below.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open Finset
open scoped Topology

variable {r C : ℝ} {b n : ℕ} {c : ℕ → ℝ}

theorem fit_eq_gain (r : ℝ) (hn : 0 < n) (i : ℕ) :
    fit (signal r 1 n i) = gain (powerPrior r i) (noise n) := by
  rw [signal_one,gain_eq_response _ hn];rfl

theorem tendsto_prefix (r : ℝ) (c : ℕ → ℝ) (J : ℕ) :
    Tendsto (fun n => ∑ i ∈ range J, charge r c n i) atTop (𝓝 0) := by
  have h (i) : Tendsto (fun n => charge r c n i) atTop (𝓝 0) := by
    have hh := tendsto_gain (power_pos r i) tendsto_noise
    have he := (hh.sub (hh.pow 2)).const_mul (c i^2)
    rw [one_pow,sub_self,mul_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [charge,defect,fit_eq_gain _ hn]
  simpa using tendsto_finsetSum (range J) (fun i _ => h i)

theorem hasSum_weight (hc : compatible c (powerPrior r)) (hn : 0 < n) :
    HasSum (weight r c 1 n) (effective c (powerPrior r) n) := by
  unfold weight effective
  simp_rw [fit_eq_gain _ hn,postVar_eq]
  exact (post_summable hc (noise_ne hn)).hasSum

theorem hasSum_charge (hc : compatible c (powerPrior r)) (hn : 0 < n) :
    HasSum (charge r c n)
      (effective c (powerPrior r) n-(sampleVar c (powerPrior r) (noise n):ℝ)) := by
  unfold effective
  rw [postVar_eq,sampleVar_eq]
  have ht := (post_summable hc (noise_ne hn)).hasSum.sub (sample_summable hc (noise_ne hn)).hasSum
  convert ht using 1
  funext i
  rw [charge,defect,fit_eq_gain _ hn,mul_sub]

theorem exists_effective_sub_sampleVar_le (hr : 0 < r) (hC : 0 < C)
    (hc : compressed c C) (hu : compatible c (powerPrior r)) (L : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n →
      L*(effective c (powerPrior r) n-(sampleVar c (powerPrior r) (noise n):ℝ)) ≤
        L*(∑ i ∈ range J, charge r c n i) + overhead r C*effective c (powerPrior r) n := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_rpow_atTop (by positivity : 0 < 2*r)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2))).exists
  obtain ⟨J,hJ⟩ := exists_many_steps_le hr (b := b) hb' hb hC hc L
  refine ⟨J,fun n hn => ?_⟩
  refine le_of_tendsto_of_tendsto'
    ((hasSum_charge hu hn).tendsto_sum_nat.const_mul (L:ℝ))
    (tendsto_const_nhds.add ((hasSum_weight hu hn).tendsto_sum_nat.const_mul (overhead r C)))
    (fun N => (hJ n N).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sum_nonneg fun i _ => weight_nonneg _ _ _ _ _))
    (by unfold overhead;positivity))

theorem exists_eventually_le_effective (h : c ≠ 0) (hu : compatible c (powerPrior r)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ effective c (powerPrior r) n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp : 0 < c i^2 := sq_pos_of_ne_zero hi
  refine ⟨c i^2/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_gain (power_pos r i) tendsto_noise).eventually
    (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with n hn he
  rw [effective,postVar_eq]
  refine le_trans ?_ ((post_summable hu (noise_ne hn)).le_tsum i
    (fun j _ => mul_nonneg (sq_nonneg _) (gain_mem_Icc_zero _ _).1))
  linarith [mul_le_mul_of_nonneg_left he.le hp.le]

end NonparametricBayes.WhiteNoise
