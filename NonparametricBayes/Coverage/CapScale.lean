/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpeedEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growing search windows and minimum dimension
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The permitted cap may be any nonnegative function eventually bounded by a fixed multiple of the square root of log precision.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology

def capScale (C p : ℝ) := 2*C+2*p+1

theorem exp_le_effective {n p A C : ℝ} (hp : 0 ≤ p) (hc : 0 < C) (hn : 1 ≤ log n)
    (hn' : 0 < n) (ha : A ∈ Icc 0 (C*√(log n))) :
    exp (√(log n)/capScale C p) ≤ effective A p n := by
  have hl := zero_lt_one.trans_le hn
  have hx : 1 ≤ √(log n) := Real.one_le_sqrt.mpr hn
  have ht : degree A p ≤ capScale C p * √(log n) := by
    unfold degree capScale
    nlinarith [ha.2]
  have hd := zero_lt_one.trans_le (one_le_degree ha.1 hp)
  have hk : 0 < capScale C p := by unfold capScale;positivity
  rw [effective,Real.rpow_def_of_pos hn',exp_le_exp,← div_eq_mul_one_div]
  change √(log n)/capScale C p ≤ log n/degree A p
  rw [div_le_div_iff₀ hk hd]
  refine (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← sq,sq_sqrt hl.le,mul_comm]

theorem tendsto_penalty (p B C : ℝ) (hp : 0 ≤ p) (hc : 0 < C) :
    Tendsto (fun n : ℝ => (1+C*√(log n))^2*38*budget B n /
      exp (√(log n)/capScale C p)) atTop (𝓝 0) := by
  have hk : 0 < capScale C p := by unfold capScale;positivity
  let D := (1+C)^2*38*64*price B*2^6
  have hD : 0 ≤ D := by unfold D price;positivity
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 14).comp
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).atTop_div_const hk)
  have he := ht.const_mul (D*capScale C p^14)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => by unfold budget price;positivity) ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hx : 1 ≤ √(log n) := one_le_sqrt.mpr hn
  have hu : (1+C*√(log n))^2*38*budget B n ≤ D*√(log n)^14 := by
    have h₁ := pow_le_pow_left₀ (by positivity) (show 1+C*√(log n) ≤
      (1+C)*√(log n) by linarith) 2
    have h₂ := pow_le_pow_left₀ (by linarith) (show 1+log n ≤ 2*log n by linarith) 6
    unfold budget logScale
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 38))
      (mul_le_mul_of_nonneg_left h₂ (by unfold price;positivity : 0 ≤ 64*price B))
      (by unfold price;positivity) (by positivity)).trans_eq ?_
    unfold D
    rw [show √(log n)^14 = log n^7 by rw [show 14=2*7 by decide,pow_mul,
      sq_sqrt (by linarith)],mul_pow (1+C),sq_sqrt (by linarith)]
    ring
  simp only [Function.comp_apply,exp_neg]
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  field_simp

end NonparametricBayes.AdaptiveCredibleBall
