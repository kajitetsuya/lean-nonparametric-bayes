/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.PolishedBlock
public import NonparametricBayes.Coverage.HeadInformation

/-! # Local block energy from the signal part of the score
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. An inequality between coefficients avoids dividing by a possibly zero polished block energy.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

def blockPrice (ρ B A : ℝ) := 2*(1+B)^2*(2*ρ)^(1+2*A)

variable {a p B ρ n N A x z : ℝ} {k t : Seq} {M : ℕ}

theorem log_le_blockPrice (hr : 2 ≤ ρ) (hb : 1 ≤ B) (ha : 0 ≤ a) (hu : a ≤ A)
    (hN : 0 < N) (hx : 1 ≤ x) (hf : N ≤ 2*ρ*x) (hl : log N ≤ 2*log x)
    (hz : 1/(1+B) ≤ z) :
    N*log N ≤ blockPrice ρ B A*N^(-2*a)*(log x*x^(1+2*a)*z^2) := by
  have hxp := zero_lt_one.trans_le hx
  have hρ : 0 < ρ := by linarith
  have hB : 0 < B := by linarith
  have he : 1 ≤ (1+B)^2*z^2 := by
    rw [← mul_pow]
    exact one_le_pow₀ ((div_le_iff₀' (by positivity)).mp hz)
  have ht : N^(1+2*a) ≤ (2*ρ)^(1+2*A) * x^(1+2*a) := by
    refine (rpow_le_rpow hN.le hf (by positivity : 0 ≤ 1+2*a)).trans ?_
    rw [mul_rpow (by positivity) hxp.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le
      (by linarith) (by linarith)) (by positivity)
  have hn : N = N^(-2*a)*N^(1+2*a) := by
    rw [← rpow_add hN,show -2*a+(1+2*a) = 1 by ring,rpow_one]
  have hi := log_nonneg hx
  calc
    N*log N ≤ N*(2*log x) := mul_le_mul_of_nonneg_left hl hN.le
    _ = N^(-2*a)*N^(1+2*a)*(2*log x) := by nth_rw 1 [hn]
    _ ≤ N^(-2*a)*((2*ρ)^(1+2*A)*x^(1+2*a))*(2*log x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    _ ≤ N^(-2*a)*((2*ρ)^(1+2*A)*x^(1+2*a))*(2*log x)*((1+B)^2*z^2) :=
      le_mul_of_one_le_right (by positivity) he
    _ = _ := by unfold blockPrice;ring

theorem sq_mul_effective_le_blockPrice (h : mild k p B) (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) A)
    (hr : 2 ≤ ρ) (he : ready (effective a p n) ρ M)
    (t : Seq) {i : ℕ} (hi : i ∈ window ρ (start (effective a p n) ρ)) :
    t i^2*(effective a p n*log (effective a p n)) ≤
      blockPrice ρ B A*rateSq a p n * info k t n a i := by
  obtain ⟨h₁,h₂,h₃⟩ := ready_frequency hr he hi
  have hu := log_le_blockPrice hr h.2.1 ha.1 ha.2
    (show 0 < effective a p n by linarith [he.1]) (freq_ge i)
    h₂ h₃ (h.one_le_multiplier hn ha.1 h₁)
  rw [info_eq h hn,rate_eq ha.1 h.1 hn]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg (t i))).trans_eq (by ring)

end NonparametricBayes.AdaptiveCredibleBall
