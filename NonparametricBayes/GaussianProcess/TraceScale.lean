/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceTail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Optimizing the spectral moment order
Rosa, arXiv:2512.20503v1, Theorem 2. An order floor of n θ² S / (400 R) handles the
large-deviation regime. The zero order uses probability at most one.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

variable {s θ n R : ℝ}

def exponent (n θ s R : ℝ) := n*θ^2*s/R

theorem two_mul_factor_le_sq {k : ℕ} (hn : 0 ≤ n) (hs : 0 ≤ s) (hr : 0 < R)
    (hθ : θ ∈ Icc (0:ℝ) 1)
    (hk : ((k+1:ℕ):ℝ) ≤ exponent n θ s R / 400) :
    2*(factor R k*(n*θ*s/4+2*n*s)) ≤ (n*θ*s/4)^2 := by
  have hθ' := hθ.1
  have hu : n*θ*s/4+2*n*s ≤ 9/4*n*s := by
    linarith [mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg hn hs)]
  have hf : factor R k ≤ n*θ^2*s/100 := by
    unfold exponent at hk
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ hr] at hk
    unfold factor
    push_cast at *
    linarith
  have h₀ := mul_le_mul hf hu (by positivity) (by positivity)
  linarith [sq_nonneg (n*θ*s)]

theorem order_price_le {j : ℕ} {x : ℝ} (hj : (j:ℝ) ≤ exp (x/800)) :
    (j:ℝ) / 4^⌊x/400⌋₊ ≤ exp (1-x/800) := by
  let m := ⌊x/400⌋₊
  have hm : exp (m:ℝ) ≤ (4:ℝ)^m := by
    rw [← mul_one (m:ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _
  rw [div_le_iff₀ (by positivity)]
  refine hj.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le))
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold m
  linarith [Nat.lt_floor_add_one (x/400)]

end NonparametricBayes.EmpiricalGram
