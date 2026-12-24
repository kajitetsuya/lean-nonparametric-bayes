/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PointDesign
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # The Kolmogorov series is strictly positive
GV (2017), Corollary 12.4, p. 365. Index the first exponential by zero.
Pairing consecutive terms proves positivity for every positive
threshold, including the small-threshold regime.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

def gaussianTerm (t : ℝ) (j : ℕ) := exp (-2*(j+1:ℝ)^2*t^2)
def alternatingTerm (t : ℝ) (j : ℕ) := (-1:ℝ)^j*gaussianTerm t j
def kolmogorov (t : ℝ) := 2*∑' j, alternatingTerm t j

theorem series_summable {t : ℝ} (ht : 0 < t) : Summable (alternatingTerm t) := by
  have h : exp (-2*t^2) < 1 := exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ht])
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (exp_pos _).le h) ?_
  intro j
  rw [alternatingTerm,gaussianTerm,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_pos (exp_pos _),← exp_natCast_mul]
  exact exp_le_exp.mpr (by
    have he : (j:ℝ) ≤ (j+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg t)])

theorem pair_positive {t : ℝ} (ht : 0 < t) (j : ℕ) :
    0 < alternatingTerm t (2*j)+alternatingTerm t (2*j+1) := by
  unfold alternatingTerm gaussianTerm
  rw [pow_succ (-1:ℝ) (2*j),pow_mul (-1:ℝ) 2 j,neg_one_sq,one_pow,one_mul,one_mul,neg_one_mul]
  rw [← sub_eq_add_neg,sub_pos,exp_lt_exp]
  push_cast
  have h : (2*(j:ℝ)+1)^2 < (2*j+1+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  linarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos ht)]

theorem kolmogorov_positive {t : ℝ} (ht : 0 < t) : 0 < kolmogorov t := by
  have he := (series_summable ht).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from fun i j hij => by change 2*i=2*j at hij;omega)
  have ho := (series_summable ht).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j+1) from fun i j hij => by change 2*i+1=2*j+1 at hij;omega)
  have hh : HasSum (alternatingTerm t) _ := HasSum.even_add_odd he.hasSum ho.hasSum
  have hp := (he.add ho).tsum_pos (fun i => (pair_positive ht i).le) 0 (pair_positive ht 0)
  rw [Summable.tsum_add he ho] at hp
  unfold kolmogorov
  rw [hh.tsum_eq]
  exact mul_pos two_pos hp

end NonparametricBayes.BridgeLimit
