/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FlatGridLoss

/-! # A shrinking logarithmic target below the grid obstruction
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2, PDF p. 11. The radius uses K = exp (−3) and a
nominal one-dimensional rate of order √(1+log n) n^(−1/4).
A fixed positive coefficient is allowed to be arbitrarily small.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

def radius (B n : ℝ) :=
  B * (log n)^(1+log (exp (-3)):ℝ) * √(1+log n) * n^(-(1/4):ℝ)

theorem radius_sq {n : ℝ} (hn : 1 < n) (B : ℝ) :
    radius B n ^ 2 = B^2*(1+log n)/((log n)^4 * √n) := by
  have hl := log_pos hn
  have hp := zero_lt_one.trans hn
  unfold radius
  rw [log_exp,show (1:ℝ)+ -3 = -((2:ℕ):ℝ) by norm_num,rpow_neg hl.le,
    rpow_natCast,mul_pow,← rpow_mul_natCast hp.le,show -(1/4:ℝ)*((2:ℕ):ℝ) = -(1/2) by norm_num,
    rpow_neg hp.le,← sqrt_eq_rpow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp

theorem eventually_sq_radius_le {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, 0 < m → m ≤ √(n:ℝ) →
      radius B n ^ 2 ≤ (a*√m)^2 * (1/m)^2 / 512 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp ht
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually (eventually_ge_atTop 1),
    ht'.eventually (eventually_ge_atTop (1024*B^2/a^2))] with n hn hl hb
  change 1 ≤ log n at hl
  change 1024*B^2/a^2 ≤ (log n)^3 at hb
  have hl' := zero_lt_one.trans_le hl
  intro m hm he
  rw [radius_sq (by exact_mod_cast hn : 1 < (n:ℝ)),mul_pow,sq_sqrt hm.le]
  have H : 512*(B^2*(1+log n)) ≤ a^2*(log n)^4 := by
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp hb) hl'.le,
      mul_le_mul_of_nonneg_left hl (sq_nonneg B)]
  calc
    _ ≤ a^2/(512*√(n:ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right H (sqrt_nonneg (n:ℝ))]
    _ ≤ a^2/(512*m) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by field_simp

theorem abs_wave_le_one_and_two_le {a m K : ℝ} (ha : 0 < a) (hm : 1 ≤ m) (hu : a ≤ 1)
    (hk : 2*a^2 ≤ K^2) :
    (∀ x, |wave (1/m) (a*√m) x| ≤ 1) ∧
    ∀ x y, 2*|wave (1/m) (a*√m) x-wave (1/m) (a*√m) y|^2 ≤ K^2*|x-y| := by
  have hp := zero_lt_one.trans_le hm
  constructor
  · intro x
    refine (abs_wave_le (by positivity) (by positivity) x).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
    have hh : √m ≤ m := by
      rw [sqrt_le_iff];exact ⟨hp.le,by nlinarith⟩
    exact (mul_le_of_le_one_left (sqrt_nonneg _) hu).trans hh
  intro x y
  refine (wave_holder_le (by positivity) x y).trans ?_
  rw [mul_pow,sq_sqrt hp.le]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact le_trans (by apply le_of_eq;field_simp) hk

end NonparametricBayes.DeepGaussianProcess
