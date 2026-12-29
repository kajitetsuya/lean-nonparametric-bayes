/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Hellinger.TailIntegration
public import Mathlib.Tactic.FieldSimp

/-! # Exponentially tilted tails with a movable cutoff
GV (2017), Lemma B.2, pp. 518–519. The power in the log moment can be real.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem tilted_power_le {z t b k : ℝ} (hz : 0 < z) (ht : z ≤ t)
    (hk : 0 ≤ k) (hb : k ≤ b*z) :
    t^k ≤ z^k * exp (-(b*z)) * exp (b*t) := by
  have hp := hz.trans_le ht
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hz,
    ← exp_add, ← exp_add, Real.exp_le_exp]
  have he := Real.log_le_sub_one_of_pos (div_pos hp hz)
  rw [Real.log_div hp.ne' hz.ne'] at he
  have hu := (mul_le_mul_of_nonneg_left he hk).trans
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ((one_le_div hz).mpr ht)))
  rw [mul_sub, mul_sub, mul_assoc b z, mul_div_cancel₀ _ hz.ne'] at hu
  linarith

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- The integral on the right may be infinite. -/
theorem tailLogMoment_tilt_le (h : P ≪ Q) {z b k : ℝ} (hz : 0 < z)
    (hk : 0 ≤ k) (hb : k ≤ b*z) :
    tailLogMoment P Q (exp z) k ≤ ENNReal.ofReal (z^k * exp (-(b*z))) *
      ∫⁻ x, ENNReal.ofReal (exp (b * llr P Q x)) ∂P := by
  rw [tailLogMoment_of_ac h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem (measurableSet_tailEvent P Q (exp z))] with x hx
  change log (exp z) < llr P Q x at hx
  rw [Real.log_exp] at hx
  simp only [← ENNReal.ofReal_mul (show 0 ≤ z^k * exp (-(b*z)) by positivity)]
  exact ENNReal.ofReal_le_ofReal (tilted_power_le hz hx.le hk hb)

theorem tailLogMoment_balance_le (h : P ≪ Q) {A d z b k : ℝ}
    (hm : (∫⁻ x, ENNReal.ofReal (exp (b * llr P Q x)) ∂P) ≤ ENNReal.ofReal A)
    (hz : 0 < z) (hk : 0 ≤ k) (hb : k ≤ b*z) (he : exp (-(b*z)) * A ≤ d) :
    tailLogMoment P Q (exp z) k ≤ ENNReal.ofReal (z^k * d) := by
  refine (tailLogMoment_tilt_le h hz hk hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hm zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))

end NonparametricBayes
