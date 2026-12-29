/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HorseshoeLaw

/-! # Horseshoe interval mass and posterior contraction
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. A lower comparison on a fixed
Gaussian interval avoids any density value at zero. The scale
r = n⁻ᵃ works for a ≥ 2, also when r is the square root of the
printed variance parameter n⁻ᴬ with A ≥ 4.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_directData isProbabilityMeasure_horse

theorem le_scaled_cauchy_interval {x w B z : ℝ} (hw : 0 < w) (hb : |x|+w ≤ B)
    (hz : z ∈ Icc (1:ℝ) 2) :
    ENNReal.ofReal (π⁻¹/(1+B)^2*(w/2)) ≤ scaleLaw cauchy z (Icc x (x+w)) := by
  have hp := zero_lt_one.trans_le hz.1
  have he : |x/z|+w/z ≤ B := by
    rw [abs_div,abs_of_pos hp,← add_div]
    exact (div_le_self (by positivity) hz.1).trans hb
  have hh := le_cauchy_interval (div_pos hw hp) he
  rw [scaleLaw,Measure.map_apply (by fun_prop) measurableSet_Icc]
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hw.le hp hz.2) (by positivity))) (hh.trans (measure_mono ?_))
  intro u hu
  change x ≤ z*u ∧ z*u ≤ x+w
  rw [mul_comm]
  exact ⟨(div_le_iff₀ hp).mp hu.1,(le_div_iff₀ hp).mp (by rw [add_div];exact hu.2)⟩

def horseConstant := π⁻¹ / 2 * (gaussianReal 0 1).real (Icc 1 2)

theorem horseConstant_pos : 0 < horseConstant := by
  have he : 0 < gaussianReal 0 1 (Icc 1 2) := by
    by_contra! h
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)
      (le_bot_iff.mp h)
    rw [Real.volume_Icc] at hz
    norm_num at hz
  rw [horseConstant,measureReal_def]
  exact mul_pos (by positivity) (ENNReal.toReal_pos he.ne' (measure_ne_top _ _))

theorem intervalFloor_horse : IntervalFloor horse (|log horseConstant|+2) 1 := by
  refine intervalFloor_abs_log_add_two horseConstant_pos fun x w B hw hb => ?_
  rw [measure_horse_eq measurableSet_Icc]
  refine le_trans (b := ∫⁻ _z in Icc (1:ℝ) 2, ENNReal.ofReal (π⁻¹/(1+B)^2*(w/2))
      ∂gaussianReal 0 1) ?_ ((setLIntegral_mono' measurableSet_Icc fun _ hz =>
    le_scaled_cauchy_interval hw hb hz).trans (setLIntegral_le_lintegral _ _))
  rw [setLIntegral_const,horseConstant,measureReal_def]
  have he : 0 < B := by linarith [abs_nonneg x]
  conv_rhs => rhs;rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1;ring)

theorem tendsto_horseshoe_flat {a β : ℝ} (ha : 2 ≤ a) (hb : 0 < β)
    {g : ℕ → ℝ} (hg : Summable fun i => frequencyWeight β i*(g i)^2)
    {R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)} [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior horse (flatScale a n)))
      (directData n) (R n))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β 1 n) < sequenceLoss g f}
      ∂directData n g) atTop (𝓝 0) :=
  tendsto_flat_adaptation hb intervalFloor_horse (by positivity) ha weakTail_horse hg hr hB

end NonparametricBayes.HeavyTailedSeries
