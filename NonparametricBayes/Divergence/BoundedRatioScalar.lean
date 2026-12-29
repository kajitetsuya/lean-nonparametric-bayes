/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import NonparametricBayes.Hellinger.Definitions

/-! # Scalar exponential remainder with the factor two
GV (2017), Lemma B.3, p. 519, equations (B.3) and (B.4).
-/
@[expose] public section
open Real
namespace NonparametricBayes
open Hellinger

theorem exp_remainder_half_square_le {u : ℝ} (hu : 0 ≤ u) :
    exp u - 1 - u ≤ 2 * (exp (u/2)-1)^2 := by
  let f := fun x : ℝ => exp x - 4 * exp (x/2) + x
  have h (x : ℝ) : HasDerivAt f (exp x - 4 * (exp (x/2) * (1/2)) + 1) x := by
    exact ((Real.hasDerivAt_exp x).sub
      (((hasDerivAt_id' x).div_const 2).exp.const_mul 4)).add (hasDerivAt_id' x)
  have he (x : ℝ) : exp x = exp (x/2)^2 := by rw [sq,← exp_add,add_halves]
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (h x).differentiableAt)
    intro x
    rw [(h x).deriv, he x]
    nlinarith [sq_nonneg (exp (x/2)-1)]
  have hh := hm hu
  simp only [f,zero_div,exp_zero] at hh
  linarith [he u]

theorem exp_half_log_eq {x : ℝ} (hx : 0 < x) :
    exp (log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, div_eq_mul_one_div]

/-- The bound is stated for a likelihood density under the candidate.
The zero-density point contributes zero on the left. -/
theorem ratio_remainder_le {x M : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ M) (hu : x ≤ M) :
    x * (exp |log x| - 1 - |log x|) ≤ 2 * M * (Real.sqrt x - 1)^2 := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    simp
    linarith
  apply (mul_le_mul_of_nonneg_left (exp_remainder_half_square_le (abs_nonneg (log x))) hx).trans
  rcases le_total 1 x with h|h
  · rw [abs_of_nonneg (Real.log_nonneg h), exp_half_log_eq hp, ← mul_assoc,mul_comm x]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (sq_nonneg _)
  rw [abs_of_nonpos (Real.log_nonpos hx h), neg_div, Real.exp_neg, exp_half_log_eq hp]
  have he : x * (2 * ((√x)⁻¹-1)^2) = 2 * (√x-1)^2 := by
    have hs := Real.sqrt_pos.mpr hp
    calc
      _ = 2 * (√x * ((√x)⁻¹ - 1))^2 := by rw [mul_pow,Real.sq_sqrt hx]; ring
      _ = _ := by rw [mul_sub,mul_inv_cancel₀ hs.ne']; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (√x-1))]

/-- Bound an individual Taylor coefficient without infinite-series
interchanges. -/
theorem pow_le_factorial_remainder {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 2 ≤ k) :
    u^k ≤ (k.factorial : ℝ) * (exp u - 1 - u) := by
  have h := Real.sum_le_exp_of_nonneg hu (k+1)
  rw [Finset.sum_range_succ] at h
  have he : 1+u ≤ ∑ i ∈ Finset.range k, u^i/(i.factorial:ℝ) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (f := fun i => u^i/(i.factorial:ℝ)) (fun _ _ _ => by positivity)
    simpa [Finset.sum_range_succ] using hh
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))]
  linarith

end NonparametricBayes
