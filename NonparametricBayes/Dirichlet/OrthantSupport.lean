/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.CompactBrackets
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Uniform support of multivariate distribution functions
A corrected sufficient condition for the Euclidean conclusion of GV
(2017), Theorem 4.15, p. 73 and Proposition A.11, p. 513.
All scalar marginal distributions must be continuous for this argument.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : ProbabilityMeasure X} {g : I → X → ℝ}

/-- Finite lower-orthant brackets for continuous statistics whose
individual level sets have target mass zero. -/
theorem hasContinuityBrackets_real_lowerCuts (hg : ∀ i, Continuous (g i))
    (hp : ∀ i t, (P : Measure X) {x | g i x = t} = 0) :
    HasContinuityBrackets P (range (lowerCuts g)) := by
  let u := fun i x => (g i x : EReal)
  have hu (i) : Continuous (u i) := continuous_coe_real_ereal.comp (hg i)
  have hn (i) (r : EReal) : (P : Measure X) {x | u i x = r} = 0 := by
    by_cases h : ∃ t : ℝ, (t : EReal) = r
    · obtain ⟨t,rfl⟩ := h
      simpa [u] using hp i t
    · have he : {x | u i x = r} = ∅ := eq_empty_of_forall_notMem fun x hx => h ⟨g i x,hx⟩
      rw [he, measure_empty]
  have hs : range (lowerCuts g) ⊆ range (lowerCuts u) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨fun i => (t i : EReal), by ext; simp [u,lowerCuts]⟩
  intro ε he
  obtain ⟨F,hF,h⟩ := hasContinuityBrackets_lowerCuts hu hn ε he
  exact ⟨F,hF,fun s hS => h s (hs hS)⟩

/-- Uniform lower-orthant support at any weak support point with
atomless marginals, for an arbitrary prior on probability laws. -/
theorem lowerCuts_support [HasOuterApproxClosed X]
    {D : Measure (ProbabilityMeasure X)} (h : P ∈ D.support)
    (hg : ∀ i, Continuous (g i))
    (hp : ∀ i t, (P : Measure X) {x | g i x = t} = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set (ProbabilityMeasure X), IsOpen U ∧ P ∈ U ∧ 0 < D U ∧
      ∀ Q : ProbabilityMeasure X, Q ∈ U → ∀ t,
        |(Q : Measure X).real (lowerCuts g t) - (P : Measure X).real (lowerCuts g t)| < ε := by
  obtain ⟨U,ho,hu,hr,ht⟩ := (hasContinuityBrackets_real_lowerCuts hg hp).support h he
  exact ⟨U,ho,hu,hr, fun Q hq t => ht Q hq _ (mem_range_self t)⟩

/-- The Dirichlet process conclusion in arbitrary finite dimension.
Taking I to be a singleton recovers the real-line criterion. -/
theorem IsDirichletProcess.orthant_support {α : Measure (I → ℝ)} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure (I → ℝ))} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D) {p : ProbabilityMeasure (I → ℝ)}
    (hs : (p : Measure (I → ℝ)).support ⊆ α.support)
    (hp : ∀ (i : I) t, (p : Measure (I → ℝ)) {x | x i = t} = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set (ProbabilityMeasure (I → ℝ)), IsOpen U ∧ p ∈ U ∧ 0 < D U ∧
      ∀ q : ProbabilityMeasure (I → ℝ), q ∈ U → ∀ t : I → ℝ,
        |(q : Measure (I → ℝ)).real (Iic t) - (p : Measure (I → ℝ)).real (Iic t)| < ε :=
  lowerCuts_support (g := fun i x => x i) (h.mem_support_iff.mpr hs)
    (fun i => continuous_apply i) hp he

end NonparametricBayes
