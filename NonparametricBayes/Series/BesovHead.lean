/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovPrior

/-! # Uniform recovery to the fine cutoff
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11. The standardized truth can grow as
a power of the frequency. L² support is unnecessary for the
probability bound for the product update.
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
  isMarkovKernel_productUpdate isMarkovKernel_dataLaw

/-- The sampling kernel of wavelet coefficients observed with precision `n`. -/
def sample (n : ℕ) := dataLaw (fun _ : Index => √(n:ℝ))
/-- The posterior on wavelet coefficients for the oversmoothed product prior with base law `H`. -/
def posterior (H : Measure ℝ) [IsProbabilityMeasure H] (n : ℕ) :=
  productUpdate (productPrior H scale) (fun _ => √(n:ℝ))

theorem isMarkovKernel_sample (n) : IsMarkovKernel (sample n) := isMarkovKernel_dataLaw _
theorem isMarkovKernel_posterior (H : Measure ℝ) [IsProbabilityMeasure H] (n) :
    IsMarkovKernel (posterior H n) := isMarkovKernel_productUpdate _ _

attribute [local instance] isMarkovKernel_sample isMarkovKernel_posterior

def highSize (b : ℝ) (n : ℕ) := (n:ℝ)^(b+1)
def head (C q b : ℝ) (n : ℕ) := sharpRadius C q (log 2)⁻¹ 2 (highSize b n)
def headBad (C q b : ℝ) (n : ℕ) (g : Coeff) :=
  exceptions (↑(lowSet (highSize b n))) (fun i => miss (√(n:ℝ)) (g i) (head C q b n))

variable {C q b s p M : ℝ} {g : Coeff} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem tendsto_highSize (hb : 0 < b) : Tendsto (highSize b) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < b+1)).comp tendsto_natCast_atTop_atTop

theorem eventually_log_fast_le (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M*x+2 ≤ exp ((log x)^2) := by
  filter_upwards [eventually_ge_atTop (M+2),eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with x hm hx hl
  have hp := zero_lt_one.trans_le hx
  refine le_trans (b := exp (log x+log x)) ?_ (exp_le_exp.mpr (by nlinarith))
  rw [exp_add,exp_log hp]
  nlinarith

omit [IsProbabilityMeasure H] in
theorem eventually_resolves_head_witness (hp : 1 ≤ p) (hs : 0 < s) (hg : Envelope s p M g)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ i ∈ lowSet (highSize b n),
      Resolves H (√(n:ℝ)) (scale i) (g i) (noiseRadius (highSize b n))
        (head C q b n) (2*log (highSize b n)) := by
  have ht := tendsto_highSize hb
  have hD := inv_pos.mpr (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),ht.eventually
      (eventually_log_fast_le M)]
    with n hn hx hl hL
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

theorem tendsto_head (hp : 1 ≤ p) (hs : 0 < s) (hg : Envelope s p M g)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hb : 0 < b) :
    Tendsto (fun n => ∫⁻ y, posterior H n y (headBad C q b n g) ∂sample n g) atTop (𝓝 0) := by
  have ht := tendsto_highSize hb
  have hz : Tendsto (fun n => ENNReal.ofReal (6*highSize b n^(-(1/4:ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp ht).const_mul 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards
      [ht.eventually (eventually_ge_atTop 1),eventually_resolves_head_witness hp hs hg hf hc hq hb]
    with n hx hh
  have hp' := zero_lt_one.trans_le hx
  refine (lintegral_dataLaw_le_card (t := fun _ => √(n:ℝ)) (g := g) (s := scale)
    (R := head C q b n) hx _ hh).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold weakPrice
  refine (mul_le_mul_of_nonneg_right (card_lowSet_le_two_mul hx) (by positivity)).trans_eq ?_
  rw [show -(1+1/4:ℝ) = -(1/4)-1 by ring,rpow_sub_one hp'.ne']
  field_simp
  ring

end NonparametricBayes.BesovSeries
