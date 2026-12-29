/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Affinity

/-! # Signed intermediate approximations and arbitrary normalization
GV (2017), Lemma 9.11, pp. 243–244. For a signed intermediate
t, separate the weighted squared error and the L¹ cost of
repairing t. The first condition explicitly handles zero density.
-/
@[expose] public section
open Real
namespace NonparametricBayes

theorem root_error_le_abs {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    (√t-√u)^2 ≤ |t-u| := by
  rcases le_total t 0 with ht | ht
  · rw [sqrt_eq_zero_of_nonpos ht,zero_sub,neg_sq,sq_sqrt hu,abs_of_nonpos (by linarith)]
    linarith
  rcases le_total t u with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    nlinarith [sq_sqrt ht,sq_sqrt hu,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg t)]
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  nlinarith [sq_sqrt ht,sq_sqrt hu,
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg u)]

theorem relative_root_error_le {p t e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (h : (p-t)^2 ≤ p*e) : (√p-√t)^2 ≤ e := by
  rcases hp.eq_or_lt with h0 | h0
  · subst p
    have ht : t = 0 := by nlinarith
    simpa [ht] using he
  apply le_of_mul_le_mul_left _ h0
  refine le_trans ?_ h
  rcases le_total t 0 with ht | ht
  · rw [sqrt_eq_zero_of_nonpos ht,sub_zero,sq_sqrt hp]
    nlinarith
  have hm : p ≤ (√p+√t)^2 := by
    nlinarith [sq_sqrt hp,mul_nonneg (sqrt_nonneg p) (sqrt_nonneg t)]
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← sq_sub_sq,sq_sqrt hp,sq_sqrt ht]

theorem signed_root_error_le {p t u e : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (he : 0 ≤ e) (h : (p-t)^2 ≤ p*e) :
    (√p-√u)^2 ≤ 2*(e+|t-u|) := by
  nlinarith [relative_root_error_le hp he h,root_error_le_abs hu t,sq_nonneg (√p+√u-2*√t)]

theorem scaled_root_eq_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : ℝ) :
    (√p-s*√q)^2 = (1-s)*p+s*(s-1)*q+s*(√p-√q)^2 := by
  linear_combination (1-s)*sq_sqrt hp + (s^2-s)*sq_sqrt hq

theorem normalization_factor_two_le {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 2) (s : ℝ) :
    h ≤ 2*((1-s)^2+s*h) := by
  rcases le_total 1 (2*s) with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) hh,sq_nonneg (1-s)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu),sq_nonneg s]

end NonparametricBayes
