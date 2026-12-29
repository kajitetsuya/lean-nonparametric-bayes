/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovHead

/-! # High frequency control for all signals
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11. The comparison above the coarse
cutoff is relative to the true coefficient, so it does not require
every high frequency signal to be smaller than the noise.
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

def tailBad (s a : ℝ) (n : ℕ) (g : Coeff) :=
  exceptions (highSet ((n:ℝ)^a)) (fun i => exceed (stretch 1*|g i|+frequency i^(-(s+1))))

theorem eventually_tail_calibration_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ highSet ((n:ℝ)^a),
      |scale i| ≤ frequency i^(-(s+1))*frequency i^(-(2+3*(1:ℝ))) ∧
      |√(n:ℝ)*scale i| ≤ 1 := by
  have ht := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards
      [ht.eventually (eventually_abs_scale_le_frequency_rpow (s+6)),
        ht.eventually (eventually_abs_scale_le_frequency_rpow (1/a)),
    eventually_gt_atTop (0:ℕ)] with n hu hv hn
  intro i hi
  have hp : 0 < (n:ℝ) := by positivity
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hh : (n:ℝ)^a < frequency i := hi
  constructor
  · rw [← rpow_add hx,show -(s+1)+ -(2+3*(1:ℝ)) = -(s+6) by ring]
    exact hu i hh
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hv i hh) (sqrt_nonneg _)).trans ?_
  rw [rpow_neg hx.le,← div_eq_mul_inv,div_le_one (by positivity)]
  have hu' : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  refine (sqrt_le_self_iff.mpr (Or.inr hu')).trans ?_
  have he := rpow_le_rpow (by positivity) hh.le (by positivity : 0 ≤ 1/a)
  rwa [← rpow_mul hp.le,mul_one_div_cancel ha.ne',rpow_one] at he

variable {C q b s p M a A : ℝ} {g : Coeff} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem tendsto_tail (hf : IntervalFloor H C q) (hh : WeakTail H A)
    (ha : 0 < a) (s : ℝ) (g : Coeff) :
    Tendsto (fun n => ∫⁻ y, posterior H n y (tailBad s a n g) ∂sample n g)
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hm := (tendsto_tsum_ofReal_weakPrice zero_lt_one frequency freq_ge prices_summable).comp
    (tendsto_nat_floor_atTop.comp ht)
  have he : highError H A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hf.reserve_pos _).ne') ENNReal.ofReal_ne_top⟩
  have hz := ENNReal.Tendsto.const_mul hm (Or.inr he)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_tail_calibration_le ha s,eventually_gt_atTop (0:ℕ)] with n h hn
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

theorem profile_of_good {n : ℕ} (_ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {f : Coeff} (hl : f ∉ headBad C q b n g) (ht : f ∉ tailBad s a n g) :
    Profile s n a b (head C q b n) g f := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hx : 1 ≤ highSize b n := one_le_rpow hp (by positivity)
  have he (i) (hi : frequency i ≤ highSize b n) :
      |f i-g i| ≤ head C q b n/√(n:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_nonneg (sqrt_nonneg (n:ℝ))]
    rw [← abs_mul]
    exact le_of_not_gt fun h => hl ⟨i,(low_iff hx i).mpr hi,h⟩
  refine ⟨he none hx,fun l h i => he (some ⟨l,i⟩)
    (h.trans (rpow_le_rpow_of_exponent_le hp (by linarith : b ≤ b+1))),?_⟩
  intro l h i
  have he' : |block f l i| ≤ stretch 1*|block g l i| + dyad l^(-(s+1)) :=
    le_of_not_gt fun h' => ht ⟨some ⟨l,i⟩,h,h'⟩
  exact he'.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num [stretch] : stretch 1 ≤ 8) (abs_nonneg _)) le_rfl)

end NonparametricBayes.BesovSeries
