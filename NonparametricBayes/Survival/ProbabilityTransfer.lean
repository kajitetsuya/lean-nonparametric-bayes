/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # From data sequences to convergence in probability
Conditions with a tolerance hold with probability tending to one, for every fixed tolerance. If a property holds eventually along every subsequence of sample sizes and every choice of data that satisfies the conditions for every tolerance eventually, then the property holds with probability tending to one. The sets need not be measurable, and the sample spaces may change with the sample size.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.ProbabilityTransfer

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] {P : ∀ n, Measure (E n)}

/-- A bad set has probability tending to zero if no sequence of typical data stays in it. -/
theorem tendsto_zero {C : ∀ n, ℕ → Set (E n)} {S : ∀ n, Set (E n)} (hC : ∀ k, Tendsto (fun n => P n (C n k)ᶜ) atTop (𝓝 0))
    (h : ∀ N : ℕ → ℕ, StrictMono N → ∀ d : ∀ j, E (N j), (∀ k, ∀ᶠ j in atTop, d j ∈ C (N j) k) → ∃ j, d j ∉ S (N j)) : Tendsto (fun n => P n (S n)) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨η,hη,hf⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ ∃ᶠ n in atTop, η ≤ P n (S n) := by
    by_contra hc
    push Not at hc
    refine hn (ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_)
    exact (hc ε hε).mono fun n hn' => hn'.le
  -- the conditions up to the tolerance j hold with high probability
  have hs (j : ℕ) : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (j+1), P n (C n k)ᶜ < η := by
    have h₁ : Tendsto (fun n => ∑ k ∈ Finset.range (j+1), P n (C n k)ᶜ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (j+1)) fun k _ => hC k
    exact h₁.eventually (gt_mem_nhds hη)
  obtain ⟨N,hN,hb⟩ := extraction_forall_of_frequently fun j => hf.and_eventually (hs j)
  have hd (j : ℕ) : ∃ d : E (N j), d ∈ S (N j) ∧ ∀ k ≤ j, d ∈ C (N j) k := by
    by_contra hc
    push Not at hc
    have h₂ : S (N j) ⊆ ⋃ k ∈ Finset.range (j+1), (C (N j) k)ᶜ := fun d hd => by
      obtain ⟨k,hk,hk'⟩ := hc d hd
      exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hk'⟩
    exact absurd ((hb j).1.trans ((measure_mono h₂).trans (measure_biUnion_finset_le _ _))) (not_le.mpr (hb j).2)
  choose d hd₁ hd₂ using hd
  obtain ⟨j,hj⟩ := h N hN d fun k => (eventually_ge_atTop k).mono fun j hj => hd₂ j k hj
  exact hj (hd₁ j)

end NonparametricBayes.ProbabilityTransfer
