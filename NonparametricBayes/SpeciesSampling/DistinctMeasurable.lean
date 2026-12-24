/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorConsistency

/-! # Sums over the different observations are measurable
Used for Franssen and van der Vaart (2022), Theorem 1. The sum of a measurable function over the different values of the observations is a measurable function of the data. So the number of different values is measurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NonparametricBayes.DistinctMeasurable
open SpeciesSampling DistinctAverages

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S]

/-- The sum over the different values is a measurable function of the data. -/
theorem measurable_distinctSum {g : S → ℝ} (hg : Measurable g) (n : ℕ) : Measurable fun ω : ℕ → S => distinctSum g ω n := by
  classical
  induction n with
  | zero => simp [distinctSum]
  | succ n ih =>
    have h₁ (ω : ℕ → S) : distinctSum g ω (n+1) = if ∃ i ∈ Finset.range n, ω i = ω n then distinctSum g ω n else g (ω n)+distinctSum g ω n := by
      unfold distinctSum
      rw [Finset.range_add_one,Finset.image_insert]
      split_ifs with h
      · obtain ⟨i,hi,h₂⟩ := h
        rw [Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨i,hi,h₂⟩)]
      · exact Finset.sum_insert fun h₂ => h (Finset.mem_image.mp h₂)
    have h₂ : MeasurableSet {ω : ℕ → S | ∃ i ∈ Finset.range n, ω i = ω n} := by
      have h₃ : {ω : ℕ → S | ∃ i ∈ Finset.range n, ω i = ω n} = ⋃ i ∈ Finset.range n, {ω : ℕ → S | ω i = ω n} := by
        ext ω
        simp
      rw [h₃]
      exact Finset.measurableSet_biUnion _ fun i _ => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply n)
    rw [funext h₁]
    exact Measurable.ite h₂ ih ((hg.comp (measurable_pi_apply n)).add ih)

/-- The number of different values is a measurable function of the data. -/
theorem measurable_distinctCount (n : ℕ) : Measurable fun ω : ℕ → S => (distinctCount (prefixSample n ω) : ℝ) := by
  have h₁ (ω : ℕ → S) : (distinctCount (prefixSample n ω) : ℝ) = distinctSum (fun _ => 1) ω n := by
    rw [← sum_distinct]
    simp
  rw [funext h₁]
  exact measurable_distinctSum measurable_const n

end NonparametricBayes.DistinctMeasurable
end
