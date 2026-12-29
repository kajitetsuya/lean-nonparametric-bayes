/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.WeakSupport

/-! # Support for uniform event discrepancies
A sufficient condition for the uniform-support assertion of GV (2017),
Theorem 4.15, p. 73 and Proposition A.11, p. 513. Finitely many continuity
brackets suffice, even for an uncountable class of events.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {P : ProbabilityMeasure X} {C : Set (Set X)}

/-- Finite brackets for a class of sets. Both endpoints are continuity
sets of the target. The endpoints need not belong to the class. -/
def HasContinuityBrackets (P : ProbabilityMeasure X) (C : Set (Set X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set X),
    (∀ s ∈ F, (P : Measure X) (frontier s) = 0) ∧
    ∀ s ∈ C, ∃ l ∈ F, ∃ u ∈ F, l ⊆ s ∧ s ⊆ u ∧
      (P : Measure X).real u - (P : Measure X).real l < ε

/-- A weak neighborhood forces simultaneous accuracy on all bracketed
events. This is a statement about weak neighborhoods of P, independent
of any prior. -/
theorem HasContinuityBrackets.setOf_lt_mem_nhds (hc : HasContinuityBrackets P C)
    {ε : ℝ} (he : 0 < ε) :
    {Q : ProbabilityMeasure X | ∀ s ∈ C, |(Q : Measure X).real s - (P : Measure X).real s| < ε}
      ∈ 𝓝 P := by
  classical
  obtain ⟨F,hF,h⟩ := hc (ε/2) (half_pos he)
  have ht (s) (hs : s ∈ F) :
      Tendsto (fun Q : ProbabilityMeasure X => (Q : Measure X).real s) (𝓝 P)
        (𝓝 ((P : Measure X).real s)) := by
    have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (show Tendsto id (𝓝 P) (𝓝 P) from tendsto_id) (hF s hs)
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hh
  have hi : ∀ᶠ Q : ProbabilityMeasure X in 𝓝 P,
      ∀ s ∈ F, |(Q : Measure X).real s - (P : Measure X).real s| < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro s hs
    exact (Metric.tendsto_nhds.mp (ht s hs) (ε/2) (half_pos he)).mono
      (fun Q hQ => by rwa [Real.dist_eq] at hQ)
  filter_upwards [hi] with Q hQ
  intro s hs
  obtain ⟨l,hl,u,hu,hls,hsu,hsz⟩ := h s hs
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hQ l hl)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (hQ u hu)
  apply abs_lt.mpr
  constructor
  · have hq := measureReal_mono (μ := (Q : Measure X)) hls
    have hp := measureReal_mono (μ := (P : Measure X)) hsu
    linarith
  · have hq := measureReal_mono (μ := (Q : Measure X)) hsu
    have hp := measureReal_mono (μ := (P : Measure X)) hls
    linarith

/-- A positive open witness exists, whether or not the uniform event is measurable. -/
theorem HasContinuityBrackets.support (hc : HasContinuityBrackets P C)
    {D : Measure (ProbabilityMeasure X)} (hp : P ∈ D.support)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set (ProbabilityMeasure X), IsOpen U ∧ P ∈ U ∧ 0 < D U ∧
      ∀ Q : ProbabilityMeasure X, Q ∈ U → ∀ s ∈ C, |(Q : Measure X).real s - (P : Measure X).real s| < ε := by
  obtain ⟨U,hu,ho,hp'⟩ := mem_nhds_iff.mp (hc.setOf_lt_mem_nhds he)
  exact ⟨U,ho,hp',(Measure.mem_support_iff_forall P).mp hp U (ho.mem_nhds hp'),
    fun _ hq => hu hq⟩

end NonparametricBayes
