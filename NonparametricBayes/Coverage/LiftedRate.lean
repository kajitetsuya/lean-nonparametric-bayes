/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapThreshold

/-! # Rate separation at the forced lift
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The exponent for squared radius has a strict margin over twice the permitted inflation exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {β p n ρ : ℝ}

def allowance (β p : ℝ) := (1+2*p)/(8+8*β+8*p)

theorem allowance_pos_and_two_mul_allowance_lt_span (hb : 0 < β) (hp : 0 ≤ p) :
    0 < allowance β p ∧ 2*allowance β p < span β p := by
  have hx := one_le_degree hb.le hp
  have hy : 0 < 1+2*p := by positivity
  unfold allowance span degree
  constructor
  · positivity
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem dimension_separation_le {T N a : ℝ} (hb : 0 < β) (hp : 0 ≤ p)
    (hn : 0 < N) (ht : N ≤ T) (hr : 1 ≤ ρ) (ha : a ≤ β+1/8)
    (he : (T/N)^(degree a p) = √ρ) :
    ρ^(span β p) ≤ (T/N)^(1+2*p) := by
  have hx := zero_lt_one.trans_le hr
  have hy := (one_le_div hn).mpr ht
  have hd : 0 < degree β p+1/4 := by linarith [one_le_degree hb.le hp]
  have hu : √ρ ≤ (T/N)^(degree β p+1/4) := by
    rw [← he]
    exact rpow_le_rpow_of_exponent_le hy (by unfold degree;linarith)
  have hq := rpow_le_rpow (sqrt_nonneg _) hu
    (show 0 ≤ (1+2*p)/(degree β p+1/4) by positivity)
  rw [sqrt_eq_rpow,← rpow_mul hx.le,← rpow_mul (zero_le_one.trans hy),
    mul_div_cancel₀ _ hd.ne'] at hq
  rw [span,show (1+2*p)/(2*(degree β p+1/4)) =
    1/2*((1+2*p)/(degree β p+1/4)) by field_simp]
  exact hq

theorem rpow_mul_rateSq_le_rateSq (hn : 1 ≤ n) (hb : 0 < β) (hp : 0 ≤ p) (hr : 1 ≤ ρ)
    (hT : 1 < effective β p n) (he : ρ^2 ≤ effective β p n) :
    let a := liftBy β ρ (effective β p n)
    ρ^(span β p)*rateSq a p n ≤ rateSq β p n := by
  intro a
  obtain ⟨hl,hu⟩ := lift_bounds hr hT he β
  have hx := zero_lt_one.trans_le (dimension_range_bounds (hb.le.trans hl) hp hn).1
  have hi := zero_lt_one.trans_le hn
  have hh := dimension_separation_le hb hp hx (dimension_anti hb.le hp hn hl)
    hr hu ((effective_div_effective_eq_effective_rpow hn hb hp hl).trans (lift_power_eq hr hT β))
  rw [div_rpow (zero_lt_one.trans hT).le hx.le] at hh
  rw [rateSq,rateSq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hh) hi.le

end NonparametricBayes.AdaptiveCredibleBall
