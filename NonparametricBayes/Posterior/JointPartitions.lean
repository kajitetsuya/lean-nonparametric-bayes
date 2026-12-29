/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.PartitionLaw

/-! # Testing joint laws by finite partitions
A tool for disintegration of Dirichlet process posteriors, GV (2017),
Theorem 4.6, p. 62. Both laws may be arbitrary finite measures.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X]

/-- To compare joint laws of an observation and a random probability measure,
it suffices to work with events in the observation and finite partition
evaluations in the random measure. -/
theorem jointLaw_ext_partition_events {μ ν : Measure (X × ProbabilityMeasure X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Set X), MeasurableSet s →
      ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        (f : X → I), Measurable f → ∀ B, MeasurableSet B →
        μ (s ×ˢ (partitionVector f ⁻¹' B)) = ν (s ×ˢ (partitionVector f ⁻¹' B))) :
    μ = ν := by
  apply Measure.ext_prod
  intro s t hs ht
  let m := fun ρ : Measure (X × ProbabilityMeasure X) =>
    (ρ.restrict (s ×ˢ univ)).map Prod.snd
  have hm (ρ : Measure (X × ProbabilityMeasure X)) (u : Set (ProbabilityMeasure X))
      (hu : MeasurableSet u) : m ρ u = ρ (s ×ˢ u) := by
    unfold m
    rw [Measure.map_apply measurable_snd hu,
      Measure.restrict_apply (measurable_snd hu)]
    congr 1
    ext p
    simp [and_comm]
  have he : m μ = m ν := by
    apply law_ext_partitions
    intro I _ _ _ f hf
    ext B hB
    have hg := measurable_partitionVector hf
    rw [Measure.map_apply hg hB, Measure.map_apply hg hB,
      hm μ _ (hg hB), hm ν _ (hg hB), h s hs I f hf B hB]
  rw [← hm μ t ht, ← hm ν t ht, he]

/-- A binary refinement recovers the original partition by summing pairs. -/
theorem partitionVector_split_eq {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : X → I} (hf : Measurable f)
    {b : X → Bool} (hb : Measurable b) (p : ProbabilityMeasure X) (i : I) :
    partitionVector f p i = partitionVector (fun x => (f x, b x)) p (i,true) +
        partitionVector (fun x => (f x, b x)) p (i,false) := by
  let g := fun x => (f x, b x)
  have he : f ⁻¹' {i} = (g ⁻¹' {(i,true)}) ∪ (g ⁻¹' {(i,false)}) := by
    ext x
    cases h : b x <;> simp [g, h, Prod.mk.injEq]
  have hd : Disjoint (g ⁻¹' {(i,true)}) (g ⁻¹' {(i,false)}) :=
    Disjoint.preimage _ (disjoint_singleton.mpr (by simp))
  unfold partitionVector Measure.real
  rw [he, measure_union hd ((hf.prodMk hb) (measurableSet_singleton _)),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- The observation event can be taken to be a single cell of the very
same partition as the mass vector. -/
theorem jointLaw_ext_cells {μ ν : Measure (X × ProbabilityMeasure X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        (f : X → I), Measurable f → ∀ i B, MeasurableSet B →
        μ ((f ⁻¹' {i}) ×ˢ (partitionVector f ⁻¹' B)) =
        ν ((f ⁻¹' {i}) ×ˢ (partitionVector f ⁻¹' B))) :
    μ = ν := by
  classical
  apply jointLaw_ext_partition_events
  intro s hs I _ _ _ f hf B hB
  let b := fun x => if x ∈ s then true else false
  let g := fun x => (f x, b x)
  have hb : Measurable b := Measurable.ite hs measurable_const measurable_const
  have hg : Measurable g := hf.prodMk hb
  let l := fun (v : I × Bool → ℝ) i => v (i,true) + v (i,false)
  have hl : Measurable l := by unfold l; fun_prop
  let T := partitionVector g ⁻¹' (l ⁻¹' B)
  have ht : MeasurableSet T := measurable_partitionVector hg (hl hB)
  have he : partitionVector f ⁻¹' B = T := by
    have heq : partitionVector f = l ∘ partitionVector g :=
      funext fun p => funext fun i => partitionVector_split_eq hf hb p i
    rw [heq]
    rfl
  let E := fun i => (g ⁻¹' {(i,true)}) ×ˢ T
  have hm (i) : MeasurableSet (E i) := (hg (measurableSet_singleton _)).prod ht
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    have e₁ : g p.1 = (i,true) := hp.1
    have e₂ : g p.1 = (j,true) := hq.1
    exact hij (congrArg Prod.fst (e₁.symm.trans e₂))
  have hu : s ×ˢ T = ⋃ i, E i := by
    ext p
    simp [E, g, b, Prod.mk.injEq]
  rw [he, hu, measure_iUnion hd hm, measure_iUnion hd hm]
  exact tsum_congr (fun i => h _ g hg (i,true) _ (hl hB))

end NonparametricBayes
