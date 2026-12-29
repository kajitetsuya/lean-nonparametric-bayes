/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.BlockExclusion

/-! # A common least-favorable truth for all positive posterior powers
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 2, PDF p. 7. A single signal in the hyperrectangle
and a single constant work for every ρ in (0,1]. The lower event
is the open ball, as in the source.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isMarkovKernel_scalar isMarkovKernel_array
    isProbabilityMeasure_polynomialPrior
  isMarkovKernel_directData isMarkovKernel_posterior

variable {α β p c ρ L : ℝ}

theorem tendsto_card_bandIndex_mul_escapeFactor (hc : 0 < c) (hp : 0 < p) (ha : β < α) (hb : 0 < β)
    :
    Tendsto (fun n : ℕ => (bandIndex (complexity α β p) n).card *
      (escapeFactor p * e (-(c^2*dimension α β p n^(p*(α-β)))/2))) atTop (𝓝 0) := by
  let d := p*(α-β)
  have hd : 0 < d := mul_pos hp (sub_pos.mpr ha)
  have ht : Tendsto (fun n : ℕ => dimension α β p n) atTop atTop :=
    tendsto_effective (dim_pos hb ha.le hp) (le_refl 0)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/d)
    (c^2/2) (by positivity)).comp ((tendsto_rpow_atTop hd).comp ht)
  have hu := ENNReal.tendsto_ofReal (he.const_mul 2)
  rw [mul_zero,ENNReal.ofReal_zero] at hu
  have hv := ENNReal.Tendsto.const_mul hu (Or.inr (escapeFactor_ne_top hp))
  rw [mul_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let x := dimension α β p n
  have hx : 0 < x := by unfold x dimension effective;positivity
  have hj := (cutoff_bounds (dim_pos hb ha.le hp) (le_refl 0) hn).2.2.2
  rw [band_card,mul_left_comm,← ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl
  change ENNReal.ofReal _ * ENNReal.ofReal (exp (-(c^2*x^d)/2)) ≤
    ENNReal.ofReal (2*((x^d)^(1/d)*exp (-(c^2/2)*x^d)))
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _),← rpow_mul hx.le,mul_one_div_cancel hd.ne',
    rpow_one,← mul_assoc 2,show -(c^2/2)*x^d = -(c^2*x^d)/2 by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hj (exp_pos _).le)

theorem tendsto_lintegral_directData_saturated (hb : 0 < β) (ha : β < α) (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hl : c ≤ 1/64) (hr : 0 < ρ) (hv : ρ ≤ 1) :
    let _ := isProbabilityMeasure_law hp
    let g := saturated β c
    Tendsto (fun n => ∫⁻ y, posterior (polynomialPrior (law p) α) ρ n y
      {f | sequenceDistance g f < ENNReal.ofReal (tiny β c * scaleRate α β p n)}
      ∂directData n g) atTop (𝓝 0) := by
  intro hH g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_card_bandIndex_mul_escapeFactor hc hp ha hb) (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine le_trans ?_ (anyLarge_le (polynomialPrior (law p) α) ρ n g _
    (lintegral_observe_saturated_le_escapeFactor hb ha hp hu hc hl hr hv hn))
  refine lintegral_mono fun y => measure_mono fun f hf => ?_
  by_contra h
  exact (not_le_of_gt hf)
      (ofReal_tiny_le_sequenceDistance (by positivity : 0 < (n:ℝ)) hb ha hp hu hc h)

theorem contraction_rate_lower_bound (hb : 0 < β) (ha : β < α) (hp : 0 < p) (hu : p ≤ 1) (hl : 0 < L) :
    let _ := isProbabilityMeasure_law hp
    ∃ g : ℕ → ℝ, Hyper g β L ∧ ∃ m : ℝ, 0 < m ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      Tendsto (fun n => ∫⁻ y, posterior (polynomialPrior (law p) α) ρ n y
        {f | sequenceDistance g f < ENNReal.ofReal (m*fixedRate p α β n)}
          ∂directData n g) atTop (𝓝 0) := by
  intro hH
  let c := min L (1/64)
  have hc : 0 < c := lt_min hl (by norm_num)
  refine ⟨saturated β c,hyper_saturated _ hc (min_le_left _ _),tiny β c,
    by unfold tiny;positivity,fun ρ hr hv => ?_⟩
  refine (tendsto_lintegral_directData_saturated hb ha hp hu hc (min_le_right _ _) hr hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [rate_eq _ _ _ hn,min_eq_right ha.le]

end NonparametricBayes.TemperedPosterior
