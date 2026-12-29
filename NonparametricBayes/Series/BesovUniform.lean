/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovRate

/-! # Adaptation uniformly over Besov balls
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11, with the supremum over the truths in a ball inside
the limit. A generalization of `BesovSeries.adaptive_contraction`. The ball is given by the envelope condition of that theorem,
and the posterior is the specified product posterior, as in that theorem.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw isProbabilityMeasure_productPrior
  isMarkovKernel_productUpdate isMarkovKernel_dataLaw isMarkovKernel_sample isMarkovKernel_posterior

variable {C q b s p P M D a A r : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

omit [IsProbabilityMeasure H] in
theorem eventually_resolves_head_witness_uniform (hp : 1 ≤ p) (hs : 0 < s)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ g : Coeff, Envelope s p M g → ∀ i ∈ lowSet (highSize b n),
      Resolves H (√(n:ℝ)) (scale i) (g i) (noiseRadius (highSize b n))
        (head C q b n) (2*log (highSize b n)) := by
  have ht := tendsto_highSize hb
  have hD := inv_pos.mpr (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),ht.eventually
      (eventually_log_fast_le M)]
    with n hn hx hl hL g hg
  intro i hi
  let x := highSize b n
  have hv : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hu : (n:ℝ) ≤ x := by
    change (n:ℝ) ≤ (n:ℝ)^(b+1)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hv (by linarith : 1 ≤ b+1)
  have hk := (low_iff hx i).mp hi
  obtain ⟨hs₁,hs₂⟩ := scale_floor hl i hk
  have h₀ : |g i| ≤ M*x := by
    cases i with
    | none => exact hg.2.1.trans (le_mul_of_one_le_right hg.1 hx)
    | some i => exact (hg.abs_block_le_dyad hp hs i.1 i.2).trans (mul_le_mul_of_nonneg_left hk hg.1)
  have hz : 0 < log x := zero_lt_one.trans_le hl
  have hw : |√(n:ℝ)*scale i| * exp (-log x) ≤ 1 := by
    rw [exp_neg,exp_log (zero_lt_one.trans_le hx),← div_eq_mul_inv,
      div_le_one (zero_lt_one.trans_le hx),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) hs₂).trans
      ((sqrt_le_self_iff.mpr (Or.inr hv)).trans hu)
  obtain ⟨hr,he⟩ := sharp_price hc hq hD.le (by norm_num : (1:ℝ) ≤ 2) hl hx
  simp only [rpow_two] at he
  refine hf.resolves (abs_pos.mp ((exp_pos _).trans_le hs₁))
    (center_budget_le hz.le hD.le h₀ hs₁ hL) hw hr ?_
  exact he

/-- The low frequency error for all truths in the ball. -/
theorem eventually_lintegral_sample_le (hp : 1 ≤ p) (hs : 0 < s)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ g : Coeff, Envelope s p M g →
      (∫⁻ y, posterior H n y (headBad C q b n g) ∂sample n g) ≤ ENNReal.ofReal (6*highSize b n^(-(1/4:ℝ))) := by
  have ht := tendsto_highSize hb
  filter_upwards
      [ht.eventually (eventually_ge_atTop 1),
        eventually_resolves_head_witness_uniform (M := M) hp hs hf hc hq hb]
    with n hx hh g hg
  have hp' := zero_lt_one.trans_le hx
  refine (lintegral_dataLaw_le_card (t := fun _ => √(n:ℝ)) (g := g) (s := scale)
    (R := head C q b n) hx _ (hh g hg)).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold weakPrice
  refine (mul_le_mul_of_nonneg_right (card_lowSet_le_two_mul hx) (by positivity)).trans_eq ?_
  rw [show -(1+1/4:ℝ) = -(1/4)-1 by ring,rpow_sub_one hp'.ne']
  field_simp
  ring

/-- The high frequency error for all truths. -/
theorem eventually_lintegral_sample_le_highError (hh : WeakTail H A) (ha : 0 < a) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Coeff, (∫⁻ y, posterior H n y (tailBad s a n g) ∂sample n g) ≤
      highError H A * ∑' i, ENNReal.ofReal (weakPrice 1 (max (⌊(n:ℝ)^a⌋₊:ℝ) (frequency i))) := by
  filter_upwards [eventually_tail_calibration_le ha s] with n h g
  let X (i : Index) := max (⌊(n:ℝ)^a⌋₊:ℝ) (frequency i)
  refine lintegral_dataLaw_le_highError (s := scale) (t := fun _ => √(n:ℝ)) (g := g) zero_lt_one hh
    (highSet ((n:ℝ)^a)) X (fun i => frequency i^(-(s+1)))
    (fun i _ => (freq_ge i).trans (le_max_right _ _))
    (fun i _ => rpow_pos_of_pos (zero_lt_one.trans_le (freq_ge i)) _) ?_ (fun i hi => (h i hi).2)
  intro i hi
  have hu : (n:ℝ)^a < frequency i := hi
  unfold X
  rw [max_eq_right ((Nat.floor_le (by positivity)).trans hu.le)]
  exact (h i hi).1

/-- Adaptation uniformly over a ball. -/
theorem tendsto_iSup_lintegral_sample {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : Option Wave → F}
    (hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (he : 0 < residual s p P) (hψ : Synthesis ψ P D)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hh : WeakTail H A)
    (ha : Balanced s p P r a b) :
    Tendsto (fun n => ⨆ g ∈ {g : Coeff | Envelope s p M g},
      ∫⁻ y, posterior H n y (lossEvent ψ g (target q r n)) ∂sample n g) atTop (𝓝 0) := by
  have hb := ha.2.1.trans_le ha.2.2.1
  have h₁ : Tendsto (fun n => ENNReal.ofReal (6*highSize b n^(-(1/4:ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp (tendsto_highSize hb)).const_mul 6)
  have hm := (tendsto_tsum_ofReal_weakPrice zero_lt_one frequency freq_ge prices_summable).comp
    (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha.2.1).comp tendsto_natCast_atTop_atTop))
  have h₂ : highError H A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hf.reserve_pos _).ne') ENNReal.ofReal_ne_top⟩
  have hz := h₁.add (ENNReal.Tendsto.const_mul hm (Or.inr h₂))
  rw [mul_zero,zero_add] at hz
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    eventually_log_lt_target hc hb hq (lossConstant D M b (residual s p P))
      r,eventually_lintegral_sample_le (M := M) hp hs hf hc hq
        hb,eventually_lintegral_sample_le_highError hh ha.2.1 s]
    with n hn hL hA hlo hhi
  refine iSup₂_le fun g hg => le_trans ?_ (add_le_add (hlo g hg) (hhi g))
  have hm : MeasurableSet (headBad C q b n g) :=
    measurableSet_exceptions _ (fun _ => measurableSet_miss _ _ _)
  rw [← lintegral_add_left ((posterior H n).measurable_coe hm)]
  refine lintegral_mono fun y => le_trans (measure_mono ?_) (measure_union_le _ _)
  intro f h
  by_contra hu'
  have hpr := profile_of_good ha.2.1 hb hn (f := f)
    (fun hz => hu' (Or.inl hz)) (fun hz => hu' (Or.inr hz))
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  exact (lt_of_le_of_lt (hpr.norm_synth_le_lossConstant hg hp hl hψ h₁ hL (sqrt_nonneg _) ha he)
      hA).not_ge h

end NonparametricBayes.BesovSeries
