/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FixedPrior

/-! # A fixed sparse series prior in noiseless regression
Rosa, arXiv:2512.20503v1, Theorem 3, p. 13, with Model 1 and (2). The conditional
experiment is deterministic. The product design is the same in
every model, as is the prior over basis elements.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample
    isProbabilityMeasure_prior

abbrev Draw (n : ℕ) := Fin n → ℝ
/-- A sample: the design points and the responses. -/
abbrev Data (n : ℕ) := Draw n × Draw n
def data {n : ℕ} (j : ℕ) (u : Draw n) : Data n := (u,basis j ∘ u)
/-- The noiseless sample from the zero function at the design points `u`. -/
def zeroSample {n : ℕ} (u : Draw n) : Data n := (u,0)

theorem data_measurable {n : ℕ} (j : ℕ) : Measurable (data (n := n) j) :=
  measurable_id.prodMk (Measurable.of_eval fun i =>
    (measurable_const.indicator (show MeasurableSet (cell j) from measurableSet_Ioc)).comp
      (measurable_pi_apply i))

theorem zeroSample_measurable {n : ℕ} : Measurable (zeroSample (n := n)) :=
  measurable_id.prodMk measurable_const

/-- The sampling kernel: a random design together with the noiseless values of the basis element
`j`. -/
def response (n : ℕ) : Kernel ℕ (Data n) where
  toFun j := (sample design n).map (data j)
  measurable' := measurable_of_countable _

theorem response_apply (n j : ℕ) :
    response n j = (sample design n).map (data j) := rfl

theorem isMarkovKernel_response (n : ℕ) : IsMarkovKernel (response n) where
  isProbabilityMeasure j := by
    constructor
    rw [response_apply,Measure.map_apply (data_measurable j) MeasurableSet.univ,preimage_univ,measure_univ]

attribute [local instance] isMarkovKernel_response

variable {n : ℕ}

theorem matching_eq {u : Draw n} {j : ℕ} (h : u ∈ avoid n (cell j)) :
    data j u = zeroSample u := by
  refine Prod.ext rfl ?_
  exact funext fun i => basis_zero (h i (mem_univ i))

theorem exists_always_matching_eq (u : Draw n) : ∃ j, data j u = zeroSample u := by
  by_contra! he
  have h (j : ℕ) : ∃ i, u i ∈ cell j := by
    by_contra! hh
    exact he j (matching_eq fun i _ => hh i)
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j hij
    by_contra hn
    have hu := hg i
    rw [hij] at hu
    exact Set.disjoint_left.mp (cell_disjoint hn) hu (hg j)
  have : Finite ℕ := Finite.of_injective _ hi
  exact _root_.not_finite ℕ

theorem absolutelyContinuous_map_zeroSample :
    (sample design n).map zeroSample ≪ response n ∘ₘ prior :=
  absolutelyContinuous_map zeroSample_measurable data_measurable (response_apply n)
      measure_prior_singleton_ne_zero
    (ae_of_all _ exists_always_matching_eq)

end NonparametricBayes.UnseenBasis
