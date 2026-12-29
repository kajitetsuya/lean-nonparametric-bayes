/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rademacher moments for arbitrary real orders
Ingredient for GV (2017), Lemma K.4, p. 610.
Use the finite uniform sign average and a dimension-free, nonoptimal constant.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

def signedSum (x : I → ℝ) (s : I → Bool) := ∑ i, if s i then x i else -x i

/-- Finite version of the sub-Gaussian moment generating function bound. -/
theorem sign_exp_sum_le [DecidableEq I] (x : I → ℝ) (t : ℝ) :
    (∑ s : I → Bool, exp (t * signedSum x s)) ≤
      Fintype.card (I → Bool) * exp (t^2 * (∑ i, x i^2) / 2) := by
  classical
  let f := fun i (b : Bool) => exp (t * (if b then x i else -x i))
  have hh (i) : (∑ b, f i b) ≤ 2 * exp ((t*x i)^2 / 2) := by
    have h := Real.cosh_le_exp_half_sq (t*x i)
    rw [Real.cosh_eq] at h
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true, mul_neg]
    linarith
  calc
    _ = ∑ s : I → Bool, ∏ i, f i (s i) := by
      simp only [signedSum, Finset.mul_sum, Real.exp_sum, f]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ i, 2 * exp ((t*x i)^2 / 2) :=
      Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => (exp_pos _).le) (fun i _ => hh i)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
        mul_pow, ← Finset.sum_div, ← Finset.mul_sum, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]

/-- Dominate an arbitrary positive moment by two exponential tests. -/
theorem power_le_two_exp {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (z : ℝ) :
    |z|^p ≤ (exp (p/r*z) + exp (-(p/r)*z)) * r^p := by
  have hh : (|z|/r)^p ≤ exp (p/r*|z|) := by
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow hp.ne']
    have hu := div_pos (abs_pos.mpr hz) hr
    rw [Real.rpow_def_of_pos hu, Real.exp_le_exp]
    calc
      _ ≤ (|z|/r) * p := mul_le_mul_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hu).trans (sub_le_self _ zero_le_one)) hp.le
      _ = _ := by ring
  rw [Real.div_rpow (abs_nonneg _) hr.le] at hh
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hr p)).mp
  apply hh.trans
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h, mul_neg, neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

/-- The unnormalized moment estimate includes empty vectors and zero energy. -/
theorem sign_moment_sum_le [DecidableEq I] {p : ℝ} (hp : 0 < p) (x : I → ℝ) :
    ∑ s : I → Bool, |signedSum x s|^p ≤
      Fintype.card (I → Bool) * (2 * exp (p^2/2)) * (∑ i, x i^2)^(p/2) := by
  classical
  let A := ∑ i, x i^2
  have hn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h|h
  · have hx : ∀ i, x i = 0 := by
      intro i
      have he := Finset.single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (he.trans_eq h.symm) (sq_nonneg _))
    simp [signedSum,hx,Real.zero_rpow hp.ne',Real.zero_rpow (half_pos hp).ne']
  let r := Real.sqrt A
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have he : (p/r)^2 * A = p^2 := by
    rw [div_pow, show r^2 = A from Real.sq_sqrt hn, div_mul_cancel₀ _ h.ne']
  have hu : r^p = A^(p/2) := by
    unfold r
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
    congr 1
    ring
  calc
    _ ≤ ∑ s : I → Bool, (exp (p/r*signedSum x s) + exp (-(p/r)*signedSum x s)) * r^p :=
      Finset.sum_le_sum fun _ _ => power_le_two_exp hp hr _
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      apply (mul_le_mul_of_nonneg_right (add_le_add (sign_exp_sum_le x (p/r))
        (sign_exp_sum_le x (-(p/r)))) (Real.rpow_nonneg hr.le p)).trans_eq
      rw [neg_sq,hu]
      unfold A at he ⊢
      rw [he]
      ring

end NonparametricBayes
