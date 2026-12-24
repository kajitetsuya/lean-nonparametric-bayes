/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # Countably generated evaluation spaces of probability measures
GV (2017), Appendix A, Proposition A.5, p. 509 and §1.3, pp. 6–7.
No Polish topology is needed for the common exceptional set in
uniqueness of posteriors on laws.
-/
@[expose] public section
open MeasureTheory Set MeasurableSpace
open scoped ENNReal
namespace NonparametricBayes

theorem probabilityLaw_countablyGenerated (X : Type*) [mX : MeasurableSpace X]
    [CountablyGenerated X] : CountablyGenerated (ProbabilityMeasure X) := by
  classical
  let C := countableGeneratingSet X
  have hc : C.Countable := countable_countableGeneratingSet (α := X)
  let _ := hc.to_subtype
  let B := fun s : Finset C => ⋂ i ∈ s, i.val
  have hb : IsPiSystem (range B) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t,by ext x;simp [B];grind⟩
  have hm (s : Finset C) : MeasurableSet (B s) :=
    MeasurableSet.biInter s.countable_toSet fun i _ => measurableSet_countableGeneratingSet i.property
  have hg : mX = generateFrom (range B) := by
    refine le_antisymm ((generateFrom_countableGeneratingSet (α := X)).symm.le.trans
      (generateFrom_mono ?_)) (generateFrom_le ?_)
    · intro s hs
      refine ⟨{⟨s,hs⟩},?_⟩
      ext x
      simp only [B,mem_iInter,Finset.mem_singleton,forall_eq]
    · rintro _ ⟨s,rfl⟩
      exact hm s
  let F := fun p : ProbabilityMeasure X => fun s => (p : Measure X) (B s)
  have hf : Measurable F := Measurable.of_eval fun i =>
    (Measure.measurable_coe (hm i)).comp measurable_subtypeVal
  have he : (inferInstance : MeasurableSpace (ProbabilityMeasure X)) = MeasurableSpace.pi.comap F := by
    refine le_antisymm ?_ hf.comap_le
    suffices hi : @Measurable (ProbabilityMeasure X) (ProbabilityMeasure X)
        (MeasurableSpace.pi.comap F) ProbabilityMeasure.instMeasurableSpace id from fun _ hs => hi hs
    refine @measurable_randomMeasure_of_generator X (ProbabilityMeasure X) _ (MeasurableSpace.pi.comap F) (range B)
      hg hb id ?_
    rintro _ ⟨s,rfl⟩ U hU
    exact ⟨Function.eval s ⁻¹' U,measurable_pi_apply s hU,rfl⟩
  exact (congrArg (fun m => @CountablyGenerated (ProbabilityMeasure X) m) he).mpr
    (CountablyGenerated.comap F)

end NonparametricBayes
