/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentRatio
public import NonparametricBayes.Coverage.ExceptionalSearch
public import Mathlib.Probability.UniformOn

/-! # A dominated search experiment with a rare revealing component
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. The ordinary observations are uniform on a finite set of positive label indices. The extra outcome zero is null under the truth. On a short interval a label emits its own index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {S : Finset ℕ}

def tokenPrior (S : Finset ℕ) := uniformOn (S : Set ℕ)

theorem token_probability (hS : S.Nonempty) : IsProbabilityMeasure (tokenPrior S) :=
  isProbabilityMeasure_uniformOn S.finite_toSet (by simpa using hS)

theorem token_atom {y : ℕ} (hy : y ∈ S) :
    tokenPrior S {y} = (S.card : ℝ≥0∞)⁻¹ := by
  rw [tokenPrior,← Finset.coe_singleton,uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hy),Finset.card_singleton,
    Nat.cast_one,one_div]

def reveal (S : Finset ℕ) (a : ℝ) : Set Point :=
  (S : Set ℕ) ×ˢ Ioo (1-a) 1

theorem reveal_measurable (S : Finset ℕ) (a : ℝ) : MeasurableSet (reveal S a) :=
  S.measurableSet.prod measurableSet_Ioo

theorem reveal_first (h : 0 ∉ S) (a x : ℝ) : ((0,x) : Point) ∉ reveal S a :=
  fun hx => h hx.1

theorem reveal_interval {a : ℝ} (ha : a ≤ 1) {z : Point} (hz : z ∈ reveal S a) :
    z.2 ∈ Ioo (0:ℝ) 1 := ⟨(sub_nonneg.mpr ha).trans_lt hz.2.1,hz.2.2⟩

def signal (n : ℝ) (j : ℕ) (x : ℝ) := ordinary n (stretch n j) x

/-- The search experiment. In the revealing part of the parameter space it returns the label.
Elsewhere it returns a uniform draw from `S` with probability `signal n j x`, and zero otherwise.
-/
def searchRow (S : Finset ℕ) {n : ℝ} (_hn : 1 ≤ n) (a : ℝ) (j : ℕ) : Kernel ℝ ℕ where
  toFun x := if (j,x) ∈ reveal S a then Measure.dirac j else
    signal n j x • tokenPrior S + (1-signal n j x) • Measure.dirac 0
  measurable' := by
    have hm : Measurable (signal n j) := ordinary_measurable _ _
    refine Measurable.ite ((measurable_const.prodMk measurable_id) (reveal_measurable S a))
      measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun A _ => ?_
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact (hm.mul measurable_const).add ((measurable_const.sub hm).mul measurable_const)

theorem row_apply {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (j : ℕ) (x : ℝ) :
    searchRow S hn a j x = if (j,x) ∈ reveal S a then Measure.dirac j else
      signal n j x • tokenPrior S + (1-signal n j x) • Measure.dirac 0 := rfl

theorem row_markov (hS : S.Nonempty) {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (j : ℕ) :
    IsMarkovKernel (searchRow S hn a j) where
  isProbabilityMeasure x := by
    let := token_probability hS
    rw [row_apply]
    split
    · infer_instance
    constructor
    have hu : signal n j x ≤ 1 := ordinary_le (zero_le_one.trans hn) _ _
    simp [add_tsub_cancel_of_le hu]

theorem search_truth (h : 0 ∉ S) {n : ℝ} (hn : 1 ≤ n) (a : ℝ) :
    searchRow S hn a 0 0 = tokenPrior S := by
  rw [row_apply,ite_eq_right (reveal_first h _ _)]
  simp [signal,ordinary]

end NonparametricBayes.SieveCoverage
