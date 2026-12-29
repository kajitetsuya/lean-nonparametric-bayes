/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Orthant

/-! # Finite bracketing from compact ordered parameters
For GV (2017), Proposition A.11, p. 513. Compact parameter spaces let
us include both infinite endpoints of real thresholds. The resulting
bounds hold simultaneously on all coordinates.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes

variable {I T X : Type*} [Fintype I] [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [TopologicalSpace X] [MeasurableSpace X] {P : ProbabilityMeasure X}

theorem exists_order_box {t : I → T} {U : Set (I → T)} (hU : U ∈ 𝓝 t) :
    ∃ a b, Icc a b ∈ 𝓝 t ∧ Icc a b ⊆ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s,_,V,hV,hu⟩ := hU
  choose a b h₁ h₂ h₃ using fun i => exists_Icc_mem_subset_of_mem_nhds (hV i)
  refine ⟨a,b,?_,?_⟩
  · have he : Icc a b = univ.pi (fun i => Icc (a i) (b i)) := by
      ext z
      simp [mem_Icc, Pi.le_def]
    rw [he, nhds_pi]
    exact Filter.pi_mem_pi finite_univ (fun i _ => h₂ i)
  · intro z hz
    exact hu (show z ∈ s.pi V from fun i _ => h₃ i ⟨hz.1 i, hz.2 i⟩)

variable [CompactSpace T]

/-- A monotone set family admits finite continuity brackets if its
probability is continuous in the compact vector of parameters and
each event is a continuity set. -/
theorem hasContinuityBrackets_range_of_compact_parameters {S : (I → T) → Set X} (hm : Monotone S)
    (hn : ∀ t, (P : Measure X) (frontier (S t)) = 0)
    (hc : Continuous (fun t => (P : Measure X).real (S t))) :
    HasContinuityBrackets P (range S) := by
  classical
  intro ε hε
  let m := fun t => (P : Measure X).real (S t)
  have h (t : I → T) : ∃ a b, Icc a b ∈ 𝓝 t ∧ m b - m a < ε := by
    obtain ⟨a,b,hab,hs⟩ := exists_order_box
      (show m ⁻¹' Metric.ball (m t) (ε/2) ∈ 𝓝 t from
        (hc.tendsto t) (Metric.ball_mem_nhds _ (half_pos hε)))
    have ht := mem_of_mem_nhds hab
    have ha : |m a - m t| < ε/2 := by
      rw [← Real.dist_eq]
      exact (show dist (m a) (m t) < ε/2 from hs (left_mem_Icc.mpr (ht.1.trans ht.2)))
    have hb : |m b - m t| < ε/2 := by
      rw [← Real.dist_eq]
      exact (show dist (m b) (m t) < ε/2 from hs (right_mem_Icc.mpr (ht.1.trans ht.2)))
    exact ⟨a,b,hab,by linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]⟩
  choose a b h₁ h₂ using h
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun t => interior (Icc (a t) (b t)))
    (fun _ => isOpen_interior) (fun t _ => mem_iUnion.mpr ⟨t,mem_interior_iff_mem_nhds.mpr (h₁ t)⟩)
  refine ⟨(F.image (S ∘ a)) ∪ (F.image (S ∘ b)), ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h|h <;>
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h <;> exact hn _
  · rintro _ ⟨t,rfl⟩
    obtain ⟨z,hz,ht⟩ := mem_iUnion₂.mp (hF (mem_univ t))
    have hh := interior_subset ht
    exact ⟨S (a z),Finset.mem_union_left _ (Finset.mem_image_of_mem (S ∘ a) hz),
      S (b z),Finset.mem_union_right _ (Finset.mem_image_of_mem (S ∘ b) hz),
      hm hh.1,hm hh.2,h₂ z⟩

theorem hasContinuityBrackets_lowerCuts [FirstCountableTopology T] [OpensMeasurableSpace X]
    {g : I → X → T} (hg : ∀ i, Continuous (g i))
    (hp : ∀ i t, (P : Measure X) {x | g i x = t} = 0) :
    HasContinuityBrackets P (range (lowerCuts g)) :=
  hasContinuityBrackets_range_of_compact_parameters (fun _ _ h _ hx i => (hx i).trans (h i))
    (measure_frontier_lowerCuts_eq_zero hg hp) (continuous_lowerCuts_mass hg hp)

end NonparametricBayes
