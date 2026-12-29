/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SharpPrediction

/-! # Flexible tail prices for polynomial prior tails
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. Any slack δ>0 in the tail exponent
is allowed. The signal multiplier grows as δ decreases. This
permits both readings of the horseshoe scale on p. 5.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw

/-- The multiplier `2 * (1 + 2 * δ) / δ`. -/
def stretch (δ : ℝ) := 2*(1+2*δ)/δ

/-- The deviation level `√(2 * (1 + δ) * log x)`. -/
def deviation (δ x : ℝ) := √(2*(1+δ)*log x)

/-- The polynomial price `x ^ (-(1 + δ))`. -/
def weakPrice (δ x : ℝ) := x^(-(1+δ))

variable {A δ x g f t y s v : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem weak_score_le (hd : 0 < δ) (hx : 1 ≤ x) (hy : y ∈ good (t*g) (deviation δ x))
    (hf : stretch δ * |g| ≤ |f|) : score t y f ≤ (1+2*δ)*log x := by
  let a := deviation δ x
  have hl := log_nonneg hx
  have hs : a^2 = 2*(1+δ)*log x := sq_sqrt (by positivity)
  have h : |y| ≤ a+|t*g| := by
    change |y-t*g| ≤ a at hy
    linarith [abs_sub_abs_le_abs_sub y (t*g)]
  rw [stretch,div_mul_eq_mul_div,div_le_iff₀ hd] at hf
  have he : 2*(1+2*δ)*|t*g| ≤ |t*f| *δ := by
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_left hf (abs_nonneg t)]
  have hu : y*(t*f) ≤ (a+|t*g|)*|t*f| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(1+δ)*(1+2*δ))
  have hb := mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg (t*f))
    (by positivity : 0 ≤ 1+δ))
  have hc := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(1+δ)*(1+2*δ))
  have h₁ := congrArg (fun z : ℝ => (1+2*δ)^2*z) hs
  have h₂ := congrArg (fun z : ℝ => ((1+δ)*(1+2*δ))*z) (sq_abs (t*f))
  unfold score
  linarith only [hb,hc,h₁,h₂,sq_nonneg ((1+δ)*|t*f|-(1+2*δ)*a)]

theorem noiseCost_eq (hd : 0 < δ) (hx : 1 ≤ x) :
    noiseCost (deviation δ x) = 2*ENNReal.ofReal (weakPrice δ x) := by
  have hl := log_nonneg hx
  rw [noiseCost,deviation,sq_sqrt (by positivity),weakPrice,rpow_def_of_pos (by linarith),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  congr 3
  ring

omit [IsProbabilityMeasure H] in
theorem weak_scale_cost_le (_hd : 0 < δ) (hx : 1 ≤ x) (hv : 0 < v)
    (hh : WeakTail H A) (hs : |s| ≤ v*x^(-(2+3*δ))) :
    ENNReal.ofReal (exp ((1+2*δ)*log x)) * scaleLaw H s (exceed v) ≤
      ENNReal.ofReal A * ENNReal.ofReal (weakPrice δ x) := by
  have hp : 0 < x := by linarith
  have hA := zero_le_one.trans hh.1
  have hb : A*|s|/v ≤ A*x^(-(2+3*δ)) := by
    rw [div_le_iff₀ hv]
    exact (mul_le_mul_of_nonneg_left hs hA).trans_eq (by ring)
  refine (mul_le_mul' le_rfl
      ((hh.measure_scaleLaw_exceed_le _ hv).trans (ENNReal.ofReal_le_ofReal hb))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul hA,weakPrice,
    rpow_def_of_pos hp,rpow_def_of_pos hp,mul_left_comm,← exp_add]
  congr 3
  ring

theorem measure_reverseLaw_exceed_le (hd : 0 < δ) (hx : 1 ≤ x) (hv : 0 < v)
    (hh : WeakTail H A) (hs : |s| ≤ v*x^(-(2+3*δ))) (ht : |t*s| ≤ 1)
    (hy : y ∈ good (t*g) (deviation δ x)) :
    reverseLaw (scaleLaw H s) t y (exceed (stretch δ * |g|+v)) ≤
      (reserve H 1)⁻¹ * (ENNReal.ofReal A * ENNReal.ofReal (weakPrice δ x)) := by
  rw [reverseLaw,updateKernel_apply,
      weightedUpdate_apply (lintegral_likelihood_mem_Ioo_zero _ _ _) (measurableSet_exceed _),
    ENNReal.div_eq_inv_mul]
  refine mul_le_mul' (ENNReal.inv_le_inv.mpr (reserve_le_lintegral_scaleLaw H ht y)) (le_trans ?_
    (weak_scale_cost_le hd hx hv hh hs))
  have he : 0 ≤ stretch δ * |g| := by unfold stretch; positivity
  refine le_trans ?_ (mul_le_mul' le_rfl (measure_mono
    (show exceed (stretch δ * |g|+v) ⊆ exceed v from fun z hz =>
      lt_of_le_of_lt (le_add_of_nonneg_left he) hz)))
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_exceed _) fun f hf =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (weak_score_le hd hx hy ?_))
  exact le_trans (le_add_of_nonneg_right hv.le) (le_of_lt hf)

end NonparametricBayes.HeavyTailedSeries
