/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TwoModelLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import NonparametricBayes.PolyaTree.TreeCutoff

/-! # Polynomial prior masses and parametric selection
GV (2017), pp. 302–303, (10.38)–(10.39). At the logarithmic
parametric rate the residual evidence condition is a polynomial
small-ball condition. The equality case D=d/2 uses the log factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes

def parametricRate (D : ℝ) (n : ℕ) := √(D*(log n/n))

theorem tendsto_parametricRate (D : ℝ) : Tendsto (parametricRate D) atTop (𝓝 0) := by
  have h := (tendsto_log_sample_ratio_zero.const_mul D).sqrt
  rw [mul_zero,sqrt_zero] at h
  exact h

theorem sq_parametricRate_eq_log {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n) :
    n*(parametricRate D n)^2 = D*log n := by
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hi
  rw [parametricRate,sq_sqrt (mul_nonneg hD.le (div_nonneg (log_nonneg hi) hp.le)),
    ← mul_div_assoc,mul_div_cancel₀ _ hp.ne']

theorem tendsto_sq_parametricRate {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n : ℕ => n*(parametricRate D n)^2) atTop atTop := by
  refine ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hD).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (sq_parametricRate_eq_log hD hn).symm

theorem exp_sq_parametricRate_eq_rpow {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n) :
    exp (3*(n*(parametricRate D n)^2)) = (n:ℝ)^(3*D) := by
  have hp := zero_lt_one.trans_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [sq_parametricRate_eq_log hD hn,rpow_def_of_pos hp]
  congr 1
  ring

theorem eventually_exp_le_parametricRate_rpow {D d C : ℝ} (hd : 0 < d)
    (hc : 0 < C) (hD : d/2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      exp (-(n*(parametricRate D n)^2)) ≤ C*(parametricRate D n)^d := by
  have hD' := (half_pos hd).trans_le hD
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hD'
  have he := ((tendsto_rpow_atTop (half_pos hd)).comp ht).const_mul_atTop hc
  filter_upwards [he.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with n hn hn'
  have hi : (1:ℝ) < n := by exact_mod_cast hn'
  have hp := zero_lt_one.trans hi
  have hl := log_pos hi
  have hu : 1 ≤ C*(D*log n)^(d/2) := hn
  rw [sq_parametricRate_eq_log hD' (by omega),exp_neg,
    show exp (D*log n) = (n:ℝ)^D by rw [rpow_def_of_pos hp,mul_comm],
    parametricRate,sqrt_eq_rpow,← mul_div_assoc,
    ← rpow_mul (by positivity),show (1:ℝ)/2*d = d/2 by ring,
    div_rpow (by positivity) hp.le,← mul_div_assoc]
  exact le_trans (inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le hi.le hD))
    (by rw [← one_div];exact div_le_div_of_nonneg_right hu (by positivity))

theorem tendsto_ofReal_exp_sq_parametricRate {D : ℝ} (hD : 0 < D) {u : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(3*D))*u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (exp (3*(n*(parametricRate D n)^2)))*u n)
      atTop (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [exp_sq_parametricRate_eq_rpow hD hn]

end NonparametricBayes
