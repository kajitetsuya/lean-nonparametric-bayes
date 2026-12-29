/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.PolishedLimit

/-! # Sufficient inflation under a growing cap
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. A fixed multiple of (2ρ)^A suffices, with an explicit comparison to the displayed order. This estimate does not assume the cap is smooth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology
variable {B p ρ L A : ℝ}

/-- An inflation factor for smoothness levels up to `A`, equal to the factor at level zero times
`(2 * ρ) ^ A`. -/
def inflation (p B ρ L A : ℝ) := sufficient p B ρ L 0 * (2*ρ)^A

def inflationBase (p ρ : ℝ) := 3*ρ^(3*(1+2*p))

theorem blockPrice_scale_eq (hr : 2 ≤ ρ) (B A : ℝ) :
    blockPrice ρ B A = blockPrice ρ B 0*((2*ρ)^A)^2 := by
  have hp : 0 < 2*ρ := by linarith
  rw [blockPrice,blockPrice,rpow_add hp,← rpow_mul_natCast hp.le]
  push_cast
  rw [mul_zero,add_zero,rpow_one,mul_comm A]
  ring

theorem lossPrice_scale_le (hr : 2 ≤ ρ) (hb : 1 ≤ B) (ha : 0 ≤ A) (L : ℝ) :
    lossPrice ρ L B A ≤ lossPrice ρ L B 0*((2*ρ)^A)^2 := by
  have he : 1 ≤ ((2*ρ)^A)^2 := one_le_pow₀ (one_le_rpow (by linarith) ha)
  have hu := upper_pos hb
  have hp := zero_lt_one.trans_le hb
  unfold lossPrice biasPrice
  rw [blockPrice_scale_eq hr]
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ 3*B^2*upperPrice B+8*B by positivity)]

theorem inflation_ge (hr : 2 ≤ ρ) (hb : 1 ≤ B) (ha : 0 ≤ A) (hl : 0 ≤ L) (p : ℝ) :
    sufficient p B ρ L A ≤ inflation p B ρ L A := by
  have he := noisePrice_pos p (zero_lt_one.trans_le hb)
  have hx : 0 < ρ := by linarith
  have hh := sufficient_pos hr hl hb p 0
  have ht := lossPrice_pos hr hl hb 0
  refine (sqrt_le_iff).mpr ⟨by unfold inflation;positivity,?_⟩
  rw [inflation,mul_pow,sufficient,sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [lossPrice_scale_le hr hb ha L]) he.le

theorem two_mul_le_inflationBase (hr : 2 ≤ ρ) (hp : 0 ≤ p) : 2*ρ ≤ inflationBase p ρ := by
  have hx : 1 ≤ ρ := by linarith
  have he := rpow_le_rpow_of_exponent_le hx (show (1:ℝ) ≤ 3*(1+2*p) by linarith)
  rw [rpow_one] at he
  unfold inflationBase;linarith

theorem inflation_le_sufficient (hr : 2 ≤ ρ) (hb : 1 ≤ B) (hp : 0 ≤ p)
    (ha : 0 ≤ A) (hl : 0 ≤ L) :
    inflation p B ρ L A ≤ sufficient p B ρ L 0*(inflationBase p ρ)^A :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) (two_mul_le_inflationBase hr hp) ha)
    (sufficient_pos hr hl hb p 0).le

end NonparametricBayes.AdaptiveCredibleBall
