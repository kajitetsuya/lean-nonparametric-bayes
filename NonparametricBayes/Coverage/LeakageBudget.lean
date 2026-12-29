/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.EvidenceSearch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The cost of searching many labels
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14 and Appendix B.3, p. 68. The model count enters the same exponent as the individual leakage and the denominator allowance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology
variable {X : Type*} [MeasurableSpace X]

theorem leakage_price_le (ρ : ℕ → Measure X) (A : ℕ → Set X) (S : Finset ℕ)
    {C H s D b : ℝ} (hC : 0 ≤ C) (hS : (S.card:ℝ) ≤ exp (H*s))
    (h : ∀ j ∈ S, ρ j (A j) ≤ ENNReal.ofReal (C*exp (-(D*s)))) :
    (∑ j ∈ S, ρ j (A j))/ENNReal.ofReal (exp (-(b*s))) ≤
      ENNReal.ofReal (C*exp (-((D-H-b)*s))) := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at hh
  have he := hh.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hS (show 0 ≤ C*exp (-(D*s)) by positivity)))
  rw [div_eq_mul_inv]
  refine (mul_le_mul' he le_rfl).trans_eq ?_
  rw [← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos (exp_pos _),
    mul_left_comm, mul_div_assoc,← exp_add,← exp_sub]
  rw [show H*s + -(D*s) - -(b*s) = -((D-H-b)*s) by ring]

theorem label_price_le {n H K : ℝ} (hn : 1 ≤ n) (hh : 0 ≤ H) (hk : 1 ≤ K)
    {s : ℝ} (hs : K*log n ≤ s) : n^H ≤ exp (H*s) := by
  rw [rpow_def_of_pos (zero_lt_one.trans_le hn),exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (log_nonneg hn) hk).trans hs) hh

theorem tendsto_negligible_search {I : Type*} {l : Filter I} {s : I → ℝ}
    {C H D b : ℝ} (hd : H+b < D) (hs : Tendsto s l atTop) :
    Tendsto (fun i => ENNReal.ofReal (C*exp (-((D-H-b)*s i)))) l (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_exp_neg_atTop_nhds_zero.comp
    (hs.const_mul_atTop (show 0 < D-H-b by linarith))).const_mul C)
  simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_apply] using h

end NonparametricBayes.SieveCoverage
