/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentAssumptions

/-! # Testing and small prior mass on ordinary sieves
Rousseau and Szabó, arXiv:1609.05067v4, A2–A3, PDF pp. 8–9. The extra outcome detects departure from the truth. A polynomial envelope on labels suffices for every fixed leakage exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {n : ℝ} {j : ℕ}

theorem ordinary_neighbor_le (hn : 0 ≤ n) {s x y : ℝ}
    (h : |s*x-s*y| ≤ |s*x|/2) :
    ordinary n s y ≤ ENNReal.ofReal (exp (-(n*|s*x|^2/4))) := by
  have hd : |s*x|/2 ≤ |s*y| := by
    linarith [abs_sub_abs_le_abs_sub (s*x) (s*y)]
  have hp := pow_le_pow_left₀ (by positivity) hd 2
  rw [sq_abs (s*y)] at hp
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hp hn]

theorem entropy_cost_le (hn : 0 < n) (hl : 8*log 9 ≤ log n)
    {u : ℝ} (hu : oracleScale n ≤ u) : log 9 ≤ n*u^2/8 := by
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) hu 2
  have hp : 0 ≤ log n := (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 9))).trans hl
  rw [sq_sqrt (div_nonneg hp hn.le),div_le_iff₀ hn] at ht
  linarith

theorem shell_scale_le (hn : 1 ≤ n) (hj : (↑(j+1):ℝ) ≤ n^8) :
    √((↑(j+1):ℝ)*log n/n) ≤ n^4 := by
  have hp := zero_lt_one.trans_le hn
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  rw [← pow_mul]
  exact mul_le_mul hj (by linarith [log_le_sub_one_of_pos hp]) (log_nonneg hn) (by positivity)

theorem measure_openUniform_le_ofReal_exp_neg (hn : 1 ≤ n) (hj : (↑(j+1):ℝ) ≤ n^8)
    {γ : ℝ} (hγ : 0 ≤ γ) (hk : 7+γ ≤ (↑(j+1):ℝ))
    {S : Set ℝ} (hs : ∀ x ∈ S, |stretch n j*x| ≤ √((↑(j+1):ℝ)*log n/n)) :
    openUniform S ≤ ENNReal.ofReal (exp (-((3+γ)*log n))) := by
  have hp := zero_lt_one.trans_le hn
  have h₀ : j ≠ 0 := by
    rintro rfl
    norm_num at hk
    linarith
  have hu : S ⊆ Iic (exp (-((3+γ)*log n))) := by
    intro x hx
    have ht := (le_abs_self _).trans ((hs x hx).trans (shell_scale_le hn hj))
    rw [stretch,ite_eq_right h₀] at ht
    change x ≤ _
    apply le_of_mul_le_mul_left _ (pow_pos hp (j+1))
    refine ht.trans ?_
    have he (k : ℕ) : n^k = exp (k*log n) := by rw [exp_natCast_mul,exp_log hp]
    rw [he 4,he (j+1),← exp_add,exp_le_exp]
    push_cast at hk ⊢
    linarith [mul_le_mul_of_nonneg_right hk (log_nonneg hn)]
  exact (measure_mono hu).trans_eq (measure_openUniform_Iic_eq (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by linarith) (log_nonneg hn)))))

end NonparametricBayes.SieveCoverage
