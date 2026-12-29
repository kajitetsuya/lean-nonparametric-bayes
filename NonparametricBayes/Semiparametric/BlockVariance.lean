/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.DyadicGrowth
public import NonparametricBayes.Semiparametric.SobolevFunctional

/-! # Detecting a polynomial block of coefficients
GV (2017), Theorem 12.17(iv), pp. 386–387. A lower envelope alone rules out variance matching. There is no asymptotic equivalence hypothesis.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {c : ℕ → ℝ} {v : ℕ → ℝ≥0} {r d : ℝ} {M n k : ℕ}

theorem one_div_two_le_gain (hk : 2*r ≤ k) (hi : 0 < M) {i : ℕ} (h : i < 2*M) :
    1/2 ≤ gain (powerPrior r i) (noise ((2*M)^k)) := by
  rw [gain_eq_response _ (by positivity)]
  apply one_div_two_le_response
  have hx : 0 < (i:ℝ)+1 := by positivity
  have he : (i:ℝ)+1 ≤ 2*M := by exact_mod_cast h
  change 1 ≤ (((2*M)^k:ℕ):ℝ) * ((i:ℝ)+1)^(-2*r)
  rw [neg_mul,rpow_neg hx.le,← div_eq_mul_inv,one_le_div (by positivity)]
  push_cast
  refine (rpow_le_rpow_of_exponent_le (by simp) hk).trans ?_
  rw [rpow_natCast]
  exact pow_le_pow_left₀ hx.le he _

theorem visible_sum_le (hc : compatible c v) (hn : 0 < n)
    (h : ∀ i ∈ Finset.Ico M (2*M), 1/2 ≤ gain (v i) (noise n)) :
    ∑ i ∈ Finset.Ico M (2*M), (c i)^2 ≤ 2*effective c v n := by
  unfold effective
  rw [postVar_eq]
  have he := (post_summable hc (noise_ne hn)).sum_le_tsum (Finset.Ico M (2*M))
    (fun i _ => mul_nonneg (sq_nonneg _) (gain_mem_Icc_zero _ _).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    nlinarith only [mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg (c i))]

theorem le_block (hm : 0 < M) {D : ℝ} (hD : 0 < D) (hd : 0 < d)
    (h : ∀ i ≥ M, ((i:ℝ)+1)^d ≤ D*((i:ℝ)+1)*c i^2) :
    (M:ℝ)^d ≤ 2*D*∑ i ∈ Finset.Ico M (2*M), c i^2 := by
  have he (i) (hi : i ∈ Finset.Ico M (2*M)) : (M:ℝ)^d ≤ D*(2*M)*c i^2 := by
    obtain ⟨hx,hy⟩ := Finset.mem_Ico.mp hi
    have hs : (M:ℝ) ≤ i+1 := by exact_mod_cast (show M ≤ i+1 by omega)
    refine (rpow_le_rpow (by positivity) hs hd.le).trans ((h i hx).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (i:ℝ)+1 ≤ 2*M by exact_mod_cast hy) hD.le) (sq_nonneg _)
  have hl := Finset.sum_le_sum he
  rw [Finset.sum_const,Nat.card_Ico,show 2*M-M = M by omega,nsmul_eq_mul,← Finset.mul_sum] at hl
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  exact hl.trans_eq (by ring)

end NonparametricBayes.WhiteNoise
