/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.TransitionBand

/-! # A fixed small multiplier for each undersmoothed prior
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. The displayed canonical update is
the regular product posterior on the entire sequence space.
The statement at this stage does not require predictive dominance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_directData isMarkovKernel_directUpdate

def polySequence (α : ℝ) (_n i : ℕ) := powerScale α (freq i)

def lowerConstant (H : Measure ℝ) (α : ℝ) :=
  (gain H (bandFloor α)).toReal / 4

def lowerScale (H : Measure ℝ) (α : ℝ) (n : ℕ) :=
  lowerConstant H α * baseRate α 0 n ^ 2

variable {H : Measure ℝ} [IsProbabilityMeasure H] {α β : ℝ} {g : ℕ → ℝ}

theorem lowerConstant_pos (h : 0 < H (remote (bandFloor α))) :
    0 < lowerConstant H α := div_pos (gain_pos h) (by norm_num)

theorem sq_eq_lowerConstant (H : Measure ℝ) (ha : 0 < α) {n : ℕ} (hn : 0 < n) :
    (√(n:ℝ))^2*lowerScale H α n = lowerConstant H α * effective α 0 n := by
  have hx : 0 < effective α 0 n := by unfold effective;positivity
  have h := sqrt_effective_eq_sqrt ha (le_refl 0) (by positivity : 0 < (n:ℝ))
  rw [rpow_zero,mul_one] at h
  rw [lowerScale,mul_left_comm,← mul_pow,← h,sq_sqrt hx.le]

theorem eventually_lintegral_directData_le (ha : 0 < α) (hb : α < β)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2)) (H : Measure ℝ)
    [IsProbabilityMeasure H] :
    ∀ᶠ n in atTop,
      (∫⁻ y, directUpdate H (polySequence α) n y
        {f | sequenceLoss g f ≤ ENNReal.ofReal (lowerScale H α n)} ∂directData n g) ≤
        ENNReal.ofReal (exp (-(lowerConstant H α * effective α 0 n))) := by
  have he (i) : 0 ≤ frequencyWeight β i*(g i)^2 := by unfold frequencyWeight;positivity
  filter_upwards
      [eventually_sq_le_card_bandIndex ha hb (ENNReal.ofReal_tsum_of_nonneg he hg).symm.le
        (tsum_nonneg he),
    eventually_gt_atTop (0:ℕ)] with n hh hn
  have h : lowerConstant H α * effective α 0 n ≤ (gain H (bandFloor α)).toReal *
      (bandIndex α n).card/4 := by
    rw [band_card,lowerConstant,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.le_ceil _) ENNReal.toReal_nonneg) (by norm_num)
  refine (block_decay_le H (s := polySequence α n) (bandIndex α n) (bandFloor_pos _)
    (band_scale ha hn) hh (by unfold lowerScale lowerConstant;positivity)
    ((sq_eq_lowerConstant H ha hn).trans_le h)).trans ?_
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h))

theorem tendsto_polynomial (ha : 0 < α) (hb : α < β)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (h : 0 < H (remote (bandFloor α))) :
    Tendsto (fun n => ∫⁻ y, directUpdate H (polySequence α) n y
      {f | sequenceLoss g f ≤ ENNReal.ofReal (lowerScale H α n)} ∂directData n g)
      atTop (𝓝 0) := by
  have ht := (tendsto_effective ha (le_refl 0)).const_mul_atTop (lowerConstant_pos h)
  have hz := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  rw [ENNReal.ofReal_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) (eventually_lintegral_directData_le ha hb hg H)

theorem log_lower_subset (_ha : 0 < α) {δ : ℝ} (hd : 0 < δ)
    (h : 0 < H (remote (bandFloor α))) (g : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, {f | sequenceDistance g f ≤
      ENNReal.ofReal (baseRate α 0 n * (log n)^(-δ))} ⊆
      {f | sequenceLoss g f ≤ ENNReal.ofReal (lowerScale H α n)} := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := ((tendsto_rpow_neg_atTop hd).comp ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (lowerConstant_pos h)),ht.eventually
    (eventually_gt_atTop 0)] with n hn hl
  intro f hf
  change sequenceDistance g f ≤ ENNReal.ofReal (baseRate α 0 n * (log n)^(-δ)) at hf
  have hp : 0 < log n := hl
  have he := ENNReal.rpow_le_rpow hf (by positivity : 0 ≤ ((2:ℕ):ℝ))
  rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast] at he
  rw [sequenceDistance_sq,← ENNReal.ofReal_pow (by unfold baseRate;positivity),mul_pow] at he
  exact he.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (le_of_lt hn) (sq_nonneg _)).trans_eq (mul_comm _ _)))

end NonparametricBayes.HeavyTailedSeries
