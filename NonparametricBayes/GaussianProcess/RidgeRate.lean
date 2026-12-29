/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NoiseTruncation

/-! # The design rate with separate noise and dimension powers
Rosa, arXiv:2512.20503v1, Theorem 1. Allocate the unused exponent 1−p−β to the noise
cutoff. This includes the endpoint with a uniform variance bound
and does not constrain β relative to the embedding exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

variable {p β N A D C V B e j t b u : ℝ}

def riskConstant (A D C V B : ℝ) := C^2*A+(C^2*B+C*V)*D

theorem oracle_le_riskConstant (hn : 1 ≤ N) (hex : β+p ≤ 1)
    (hc : 0 ≤ C) (hv : 0 ≤ V) (hb : 0 ≤ b) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (he : e+u ≤ A*N^(1-β)) (ht : j+t ≤ D*N^p)
    (hu : b ≤ B*N^(1-β-p)) :
    oracle C V b e j t u ≤ riskConstant A D C V B * N^(1-β) := by
  have hp := zero_lt_one.trans_le hn
  have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg C)
  have h₂ : C^2*b+C*V ≤ (C^2*B+C*V)*N^(1-β-p) := by
    have hx := one_le_rpow hn (show 0 ≤ 1-β-p by linarith)
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg C),
      mul_le_mul_of_nonneg_left hx (mul_nonneg hc hv)]
  have h₃ : (C^2*b+C*V)*(j+t) ≤ (C^2*B+C*V)*D*N^(1-β) := by
    refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C^2*b+C*V)) ?_
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ D*N^p)).trans_eq ?_
    conv_rhs => rw [show 1-β = (1-β-p)+p by ring,rpow_add hp]
    ring
  unfold oracle riskConstant
  linarith

theorem scaled_budget_le {n : ℕ} {L M : ℝ} (hβ : 0 ≤ β)
    (hn : 0 < n) (hM : 0 < M) (hl : 0 ≤ L)
    (h : e ≤ L*(n+1:ℝ)^(1-β)) :
    e / ((n+1:ℝ)*(M*(n:ℝ)^(-(β/2)))^2) ≤ L/M^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have ht : 0 < (n:ℝ)+1 := by positivity
  rw [mul_pow,← rpow_mul_natCast hp.le,show -(β/2)*((2:ℕ):ℝ) = -β by push_cast;ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := rpow_le_rpow_of_nonpos hp (show (n:ℝ) ≤ n+1 by linarith) (neg_nonpos.mpr hβ)
  rw [sub_eq_add_neg,rpow_add ht,rpow_one] at h
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg M),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L*((n:ℝ)+1)*M^2)]

open scoped Topology

theorem tendsto_any_diverging_multiplier {M : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    {R : ℕ → ℝ≥0∞} {L : ℝ}
    (h : ∀ᶠ n in atTop, R n ≤ ENNReal.ofReal (L/(M n)^2)) :
    Tendsto R atTop (𝓝 0) := by
  have hs := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hM
  have ht := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := L)).div_atTop hs)
  rw [ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) h

end NonparametricBayes.RidgeRegression
