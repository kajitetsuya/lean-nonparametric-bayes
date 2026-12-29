/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StructuredRisk

/-! # Converting the size cutoff to a logarithmic multiplier
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorems 1–2, especially pp. 34–36 and 42. A bounded-depth
factor counts the propagated errors. Its square also dominates
the linear price from the number of independent nodes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

def multiplier (K x : ℝ) := (log x)^(1+log (max 1 K))

theorem depth_multiplier_le {n K : ℝ} {m : ℕ} (hn : 1 ≤ log n) (hm : m ≤ log (2*log n)) :
    m * (max 1 K)^m ≤ 2^(1+log (max 1 K))*multiplier K n := by
  have hk : 1 ≤ max 1 K := le_max_left _ _
  have hp := zero_lt_one.trans_le hn
  have hq := zero_lt_one.trans_le hk
  have h₁ : (m:ℝ) ≤ 2*log n := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*log n)]
  have h₂ : (max 1 K)^m ≤ (2*log n)^log (max 1 K) := by
    rw [rpow_def_of_pos (by positivity : 0 < 2*log n),← rpow_natCast,
      rpow_def_of_pos hq,mul_comm (log (max 1 K))]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (log_nonneg hk))
  refine le_trans (mul_le_mul h₁ h₂ (by positivity) (by positivity)) ?_
  rw [multiplier,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,
    rpow_add (by positivity : 0 < 2*log n),rpow_one]

theorem depth_budget_le {K x u A ε : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (hx : 1 ≤ log x) (hd : m ≤ log (2*log x))
    (hu : u ≤ (A*ε)^2) :
    m*u ≤ (A * (2^(1+log (max 1 K))) * multiplier K x * ε)^2 := by
  have h₀ := depth_multiplier_le (K := K) hx hd
  let b := 2^(1+log (max 1 K))*multiplier K x
  have hb : (m:ℝ) ≤ b := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_max_left (1:ℝ) K))) h₀
  have hs : (m:ℝ) ≤ b^2 := hb.trans (by
    rw [sq]; exact le_mul_of_one_le_right (by linarith) (hm.trans hb))
  have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (A*ε))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (h.trans_eq ?_)
  unfold b
  ring

end NonparametricBayes.DeepGaussianProcess
