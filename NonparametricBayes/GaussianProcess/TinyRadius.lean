/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FiniteCenters
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Small positive Hölder radii and the printed rate floor
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Assumption 2(i) and Lemma 16, pp. 10 and 31. Evaluate the
formula at dimension one. No entropy estimate from the lemma
is used. The admissible constant layer rate passes at every n ≥ 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

/-- The small constant `10 ^ (-12)`. -/
def tiny : ℝ := 1 / 10^12
def prefactor (β : ℝ) :=
  (1+exp 1*tiny)*16*(β+3)^2*(8*exp 1*tiny^2)^(1/β:ℝ)

theorem tiny_positive : 0 < tiny := by unfold tiny;positivity

theorem prefactor_le {β : ℝ} (hb : β ∈ Icc (5/4:ℝ) (7/4)) :
    prefactor β ≤ (1/8:ℝ)^3 := by
  have hp : 0 < 8*exp 1*tiny^2 := by have := tiny_positive;positivity
  have ht : 8*exp 1*tiny^2 ≤ (5*tiny)^2 := by
    linarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (sq_nonneg tiny)]
  have hs : (8*exp 1*tiny^2)^(1/β:ℝ) ≤ 5*tiny := by
    have hh := tiny_positive
    have he : 8*exp 1*tiny^2 ≤ 1 := ht.trans (by norm_num [tiny])
    have hβ : 0 < β := by linarith [hb.1]
    refine (rpow_le_rpow_of_exponent_ge hp he
      (show 1/2 ≤ 1/β by rw [le_div_iff₀ hβ];linarith [hb.2])).trans ?_
    rw [← sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨by positivity,ht⟩
  have hh := tiny_positive
  have h₁ : 1+exp 1*tiny ≤ 2 := by
    have hu := mul_le_mul_of_nonneg_right exp_one_lt_three.le hh.le
    unfold tiny at *
    linarith
  have h₂ : (β+3)^2 ≤ 25 := by nlinarith [hb.1,hb.2]
  unfold prefactor
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h₁
    (by norm_num : (0:ℝ) ≤ 16)) h₂ (by positivity) (by norm_num)) hs
    (by positivity) (by norm_num)) ?_
  norm_num [tiny]

theorem prefactor_le_one_div {β n : ℝ} (hb : β ∈ Icc (5/4:ℝ) (7/4)) (hn : 1 ≤ n) :
    (prefactor β)^(β/(2*β+1)) * n^(-β/(2*β+1)) ≤ 1/8 := by
  have hh := tiny_positive
  have hp : 0 < β := by linarith [hb.1]
  have hu : 0 ≤ prefactor β := by unfold prefactor;positivity
  have hs : n^(-β/(2*β+1)) ≤ 1 := by
    exact rpow_le_one_of_one_le_of_nonpos hn (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by positivity))
  refine (mul_le_of_le_one_right (rpow_nonneg hu _) hs).trans ?_
  refine (rpow_le_rpow hu (prefactor_le hb) (by positivity)).trans ?_
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/8)]
  refine le_trans (rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) (show (1:ℝ) ≤ ↑(3:ℕ)*(β/(2*β+1)) by
      push_cast;rw [← mul_div_assoc,le_div_iff₀ (by positivity)];linarith [hb.1])) ?_
  rw [rpow_one]

end NonparametricBayes.DeepGaussianProcess
