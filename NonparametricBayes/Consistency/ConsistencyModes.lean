/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.DiracLimit
public import NonparametricBayes.Consistency.OuterLimit

/-! # Consistency for a chosen version of a random probability measure
GV (2017), Definition 6.1 and Proposition 6.2, pp. 123–124. The truth
and the law of the observations are separate arguments. Bayesian
disintegration is not required for these notions.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
variable {Θ I Ω : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Ω]
    {L : Filter I} {P : ∀ i, Measure (X i)} {R R' : ∀ i, X i → ProbabilityMeasure Θ}
    {θ : Θ} {π : Measure Ω} {Z : ∀ i, Ω → X i}

/-- Neighborhood consistency in outer probability for the specified update R. -/
def ConsistentInProbability (L : Filter I) (P : ∀ i, Measure (X i))
    (R : ∀ i, X i → ProbabilityMeasure Θ) (θ : Θ) : Prop :=
  ∀ U ∈ 𝓝 θ, ∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun i => P i {x | ε ≤ (R i x : Measure Θ) Uᶜ}) L (𝓝 0)

/-- Consistency on a common full-measure event for a specified coupling. -/
def ConsistentOnPaths (L : Filter I) (π : Measure Ω) (Z : ∀ i, Ω → X i)
    (R : ∀ i, X i → ProbabilityMeasure Θ) (θ : Θ) : Prop :=
  ∀ᵐ ω ∂π, ∀ U ∈ 𝓝 θ, Tendsto (fun i => (R i (Z i ω) : Measure Θ) Uᶜ) L (𝓝 0)

theorem consistency_outer_iff :
    ConsistentInProbability L P R θ ↔
      ∀ U ∈ 𝓝 θ, Tendsto (fun z : Σ i, X i => (R z.1 z.2 : Measure Θ) Uᶜ)
        (outerLimit L P) (𝓝 0) := by
  unfold ConsistentInProbability
  simp only [outerLimit_zero_iff]

/-- A version change is harmless when the external sampling laws give
vanishing outer probability to the disagreement events. -/
theorem ConsistentInProbability.congr (h : ConsistentInProbability L P R θ)
    (he : Tendsto (fun i => P i {x | R i x ≠ R' i x}) L (𝓝 0)) :
    ConsistentInProbability L P R' θ := by
  rw [consistency_outer_iff] at h ⊢
  intro U hU
  refine (h U hU).congr' ?_
  have hh := outerLimit_congr (P := P) (f := fun z => R z.1 z.2)
    (g := fun z => R' z.1 z.2) he
  filter_upwards [hh] with z hz
  simp only [hz]

omit [∀ i, MeasurableSpace (X i)] in
/-- At a first-countable point the neighborhood-specific exceptional sets
in GV Definition 6.1 may be replaced by one common null set. -/
theorem consistency_paths_iff_pointwise [(𝓝 θ).IsCountablyGenerated] :
    ConsistentOnPaths L π Z R θ ↔
      ∀ U ∈ 𝓝 θ, ∀ᵐ ω ∂π, Tendsto (fun i => (R i (Z i ω) : Measure Θ) Uᶜ) L (𝓝 0) := by
  refine ⟨fun h U hU => h.mono (fun _ hω => hω U hU),?_⟩
  intro h
  obtain ⟨B,hB⟩ := (𝓝 θ).exists_antitone_basis
  have hh := ae_all_iff.mpr fun n => h (B n)
    (hB.toHasBasis.mem_iff.mpr ⟨n,trivial,Subset.rfl⟩)
  filter_upwards [hh] with ω hω
  intro U hU
  obtain ⟨n,_,hn⟩ := hB.toHasBasis.mem_iff.mp hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω n)
    (.of_forall fun _ => bot_le) (.of_forall fun _ => measure_mono (compl_subset_compl.mpr hn))

omit [∀ i, MeasurableSpace (X i)] in
theorem ConsistentOnPaths.congr [Countable I] (h : ConsistentOnPaths L π Z R θ)
    (he : ∀ i, ∀ᵐ ω ∂π, R i (Z i ω) = R' i (Z i ω)) :
    ConsistentOnPaths L π Z R' θ := by
  filter_upwards [h,ae_all_iff.mpr he] with ω hω he'
  simpa only [← he'] using hω

variable [OpensMeasurableSpace Θ] [HasOuterApproxClosed Θ]

theorem consistency_iff_dirac_in_probability :
    ConsistentInProbability L P R θ ↔
      ∀ V ∈ 𝓝 (diracProba θ), Tendsto (fun i => P i {x | R i x ∉ V}) L (𝓝 0) := by
  rw [consistency_outer_iff,← dirac_limit_iff, tendsto_outerLimit_iff]

omit [∀ i, MeasurableSpace (X i)] in
theorem consistency_iff_dirac_on_paths :
    ConsistentOnPaths L π Z R θ ↔
      ∀ᵐ ω ∂π, Tendsto (fun i => R i (Z i ω)) L (𝓝 (diracProba θ)) := by
  simp only [ConsistentOnPaths,dirac_limit_iff]

end NonparametricBayes
