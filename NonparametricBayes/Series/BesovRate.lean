/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovTail

/-! # Adaptation with finite loss exponent and sparse signals
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11. The result includes the non-strict
tail threshold with a single additional log to absorb constants.
The estimator is the specified product posterior on sequences.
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

def logConstant (C q b : ℝ) := √(sharpConstant C q (log 2)⁻¹) * (b+1)^q
/-- The radius `(log n) ^ (q + 2) * n ^ (-r)`. -/
def target (q r : ℝ) (n : ℕ) := (log n)^(q+2)*(n:ℝ)^(-r)

theorem head_eq_logConstant {C b : ℝ} (hc : 0 ≤ C) (hb : 0 < b) (q : ℝ) {n : ℕ}
    (hn : 0 < n) (hl : 0 < log n) :
    head C q b n = logConstant C q b * (log n)^q := by
  have hD := inv_pos.mpr (log_pos (by norm_num : (1:ℝ) < 2))
  have hh : 0 ≤ sharpConstant C q (log 2)⁻¹ := by unfold sharpConstant;positivity
  rw [head,sharpRadius,highSize,log_rpow (by positivity : 0 < (n:ℝ)),sqrt_mul hh,
    show (2:ℝ)*q = q*((2:ℕ):ℝ) by push_cast;ring,
    rpow_mul_natCast (by positivity),sqrt_sq (by positivity),mul_rpow (by positivity) hl.le,
    logConstant,mul_assoc]

theorem eventually_log_lt_target {C q b : ℝ} (hc : 0 ≤ C) (hb : 0 < b) (hq : 1 ≤ q) (D r : ℝ) :
    ∀ᶠ n : ℕ in atTop, D*log n*(1+head C q b n)*(n:ℝ)^(-r) < target q r n := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop (|D| *(1+logConstant C q b)))] with n hn hl hu
  have h₁ : 1 ≤ log n := hl
  have h₂ : |D| *(1+logConstant C q b) < log n := hu
  have hp := zero_lt_one.trans_le h₁
  have he : 1 ≤ (log n)^q := one_le_rpow h₁ (by linarith)
  rw [target,head_eq_logConstant hc hb _ hn hp,rpow_add hp,rpow_two]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have h₃ : 0 ≤ logConstant C q b := by unfold logConstant;positivity
  calc
    _ ≤ |D| *log n*(1+logConstant C q b*(log n)^q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le) (by positivity)
    _ ≤ |D| *log n*((log n)^q+logConstant C q b*(log n)^q) :=
      mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)
    _ = |D| *(1+logConstant C q b)*(log n*(log n)^q) := by ring
    _ < log n*(log n*(log n)^q) := mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Measure ℝ} [IsProbabilityMeasure H] {ψ : Option Wave → E}
    {s p P M C D q A r a b : ℝ} {g : Coeff}

/-- The coefficients whose synthesized function is at distance at least `t` from that of `g`. -/
def lossEvent (ψ : Option Wave → E) (g : Coeff) (t : ℝ) :=
  {f | t ≤ ‖synth ψ f-synth ψ g‖}

theorem adaptive_contraction (hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (he : 0 < residual s p P) (hg : Envelope s p M g) (hψ : Synthesis ψ P D)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hh : WeakTail H A)
    (ha : Balanced s p P r a b) :
    Tendsto (fun n => ∫⁻ y, posterior H n y (lossEvent ψ g (target q r n)) ∂sample n g)
      atTop (𝓝 0) := by
  have hb := ha.2.1.trans_le ha.2.2.1
  have hu := (tendsto_head hp hs hg hf hc hq hb).add (tendsto_tail hf hh ha.2.1 s g)
  rw [zero_add] at hu
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    eventually_log_lt_target hc hb hq (lossConstant D M b (residual s p P)) r] with n hn hL hA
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
