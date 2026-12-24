/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TwoTangents
public import Mathlib.Analysis.MeanInequalities

/-! # Calibration of a fractional likelihood by interpolation
GV (2017), Theorem 8.43, pp. 227–228. The scale s is 1/(γ+1).
The power is α = (1−s)+sβ, allowing γ = 0.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes

theorem fractional_scalar {x u s β : ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (hs : 0 < s) (hs' : s ≤ 1) (hb : 0 < β) :
    x^((1-s)+s*β) * exp (s*(-log u)) ≤ (1-s)*x + s*(x^β/u) := by
  have hh := sub_nonneg.mpr hs'
  rcases hx.eq_or_lt with e|hp
  · subst x
    simp [Real.zero_rpow hb.ne',Real.zero_rpow (add_pos_of_nonneg_of_pos hh (mul_pos hs hb)).ne']
  have he : x^((1-s)+s*β) * exp (s*(-log u)) = x^(1-s) * (x^β/u)^s := by
    rw [Real.div_rpow (by positivity) hu.le,← Real.rpow_mul hp.le,
      Real.rpow_add hp, mul_comm β s,Real.rpow_def_of_pos hu,
      show s*(-log u) = -(log u*s) by ring,Real.exp_neg]
    ring
  rw [he]
  exact Real.geom_mean_le_arith_mean2_weighted hh hs.le hp.le (by positivity) (by ring)

theorem fractional_scaled_loss {u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hs : 0 < s) :
    expLoss (ENNReal.ofReal s * ENNReal.ofReal (-log u)) =
      ENNReal.ofReal (exp (s*(-log u))) := by
  rw [← ENNReal.ofReal_mul hs.le,expLoss,ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hs.le (neg_nonneg.mpr (Real.log_nonpos hu.le hu')))]

theorem fractional_calibration {X : Type*} [MeasurableSpace X]
    {P : Measure X} {x : X → ℝ} (hm : Measurable x) (hn : ∀ y, 0 ≤ x y)
    (h1 : (∫⁻ y, ENNReal.ofReal (x y) ∂P) ≤ 1)
    {u s β : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1) (hb : 0 < β)
    (hβ : (∫⁻ y, ENNReal.ofReal (x y ^ β) ∂P) = ENNReal.ofReal u) :
    (∫⁻ y, ENNReal.ofReal (x y ^ ((1-s)+s*β)) *
      expLoss (ENNReal.ofReal s * ENNReal.ofReal (-log u)) ∂P) ≤ 1 := by
  have hp := sub_nonneg.mpr hs'
  rw [fractional_scaled_loss hu hu' hs]
  have hi : Measurable (fun y => ENNReal.ofReal (1-s)*ENNReal.ofReal (x y)) := by fun_prop
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (1-s) * ENNReal.ofReal (x y) +
        ENNReal.ofReal s * (ENNReal.ofReal (x y^β) / ENNReal.ofReal u) ∂P := by
      refine lintegral_mono fun y => ?_
      have h := hn y
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_div_of_pos hu,← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (fractional_scalar h hu hs hs' hb)
    _ ≤ 1 := by
      rw [lintegral_add_left hi,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ (by fun_prop),hβ,ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top,mul_one]
      refine (add_le_add (mul_le_mul' le_rfl h1) le_rfl).trans_eq ?_
      rw [mul_one,← ENNReal.ofReal_add hp hs.le,sub_add_cancel,ENNReal.ofReal_one]

end NonparametricBayes
