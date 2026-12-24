/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Hellinger.KLDensityScalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A logarithmic cutoff for likelihood ratios
GV (2017), Lemma B.2, pp. 518–519. Pointwise estimates on the low-ratio region.
-/
@[expose] public section
open Real InformationTheory
namespace NonparametricBayes
open Hellinger

theorem klFun_log_large {y : ℝ} (hy : 1 ≤ y) :
    klFun (y^2) ≤ (2 + log (y^2)) * (y - 1)^2 := by
  have hp : 0 < y := by linarith
  have hs := Real.self_le_sinh_iff.mpr (Real.log_nonneg hy)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp] at hs
  have h : y * (2 * log y) ≤ y^2 - 1 := by
    have hh := mul_le_mul_of_nonneg_left hs hp.le
    rw [← mul_div_assoc, mul_sub, mul_inv_cancel₀ hp.ne'] at hh
    linarith
  unfold klFun
  rw [Real.log_pow, Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*y-1 by linarith),
    pow_nonneg (sub_nonneg.mpr hy) 3]

theorem klFun_log_cutoff {x L : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (hc : log x ≤ L) :
    klFun x ≤ (2 + L) * (√x - 1)^2 := by
  rcases le_total x 1 with h|h
  · rcases hx.eq_or_lt with e|hp
    · subst x
      simp [klFun]
      linarith
    have hk := klFun_le_klUpperCoeff_mul_hellinger (by norm_num : (1:ℝ)<4) hp
      (by linarith)
    rw [klUpperCoeff_four] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hk := klFun_log_large (Real.one_le_sqrt.mpr h)
  rw [Real.sq_sqrt hx] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem log_square_cutoff {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (hc : log x ≤ L) :
    x * (log x)^2 ≤ (2 + L)^2 * (√x - 1)^2 := by
  rcases hx.eq_or_lt with e|hp
  · subst x
    simp
    positivity
  have hy := Real.sqrt_pos.mpr hp
  have he : log x = 2 * log (√x) := by rw [Real.log_sqrt hx]; ring
  have h : √x * |log x| ≤ (2 + L) * |√x - 1| := by
    rcases le_total 1 x with hu|hu
    · have hh := sub_nonneg.mpr (Real.one_le_sqrt.mpr hu)
      rw [abs_of_nonneg (Real.log_nonneg hu), abs_of_nonneg hh]
      linarith [mul_le_mul_of_nonneg_right hc hh,Real.log_le_sub_one_of_pos hy]
    have hh := sub_nonneg.mpr (Real.sqrt_le_one.mpr hu)
    rw [abs_of_nonpos (Real.log_nonpos hx hu), abs_of_nonpos (by linarith : √x-1 ≤ 0)]
    have hi := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) hy.le
    rw [mul_sub,mul_inv_cancel₀ hy.ne'] at hi
    linarith [mul_nonneg hL hh, congrArg (fun r : ℝ => √x*r) he]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hx] at hh

theorem klFun_small_epsilon {x L : ℝ} (hx : 0 ≤ x) (hL : log (5/2) ≤ L)
    (hc : log x ≤ L) : klFun x ≤ (1 + 2*L) * (√x - 1)^2 := by
  have hl : 9/10 ≤ L := by
    refine le_trans ((Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<5/2)).mpr ?_) hL
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/10)) (exp_pos (9/10)).le
    rw [← exp_add,show (9:ℝ)/10+1/10=1 by norm_num] at h
    linarith [Real.exp_one_lt_d9]
  rcases le_total 1 L with hu|hu
  · exact (klFun_log_cutoff hx hu hc).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rcases hx.eq_or_lt with e|hp
  · subst x
    simp [klFun]
    linarith
  have h := klFun_le_klUpperCoeff_mul_hellinger (Real.one_lt_exp_iff.mpr zero_lt_one)
    hp ((Real.log_le_iff_le_exp hp).mp (hc.trans hu))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold klUpperCoeff
  nlinarith [Real.sq_sqrt (exp_pos 1).le,Real.exp_one_lt_d9]

end NonparametricBayes
