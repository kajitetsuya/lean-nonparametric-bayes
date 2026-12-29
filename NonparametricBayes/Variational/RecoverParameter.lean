/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.SpikeFeatures
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Relative entropy under almost sure recovery
Nieman and Szabó, arXiv:2504.03321v1, (3)–(8), PDF pp. 4–5.
Use a measurable inverse only on a common full set. Parameter
codes that agree at the zero signal cause no change in KL.
-/
@[expose] public section
noncomputable section
open MeasureTheory InformationTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem exists_recover_on_set [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace.CountablySeparated Y]
    {f : X → Y} (hf : Measurable f) {S : Set X} (hs : MeasurableSet S) (hi : InjOn f S) :
    ∃ g : Y → X, Measurable g ∧ ∀ x ∈ S, g (f x) = x := by
  have : StandardBorelSpace S := hs.standardBorel
  have he := (hf.comp measurable_subtypeVal).measurableEmbedding
    (show Function.Injective (f ∘ (Subtype.val : S → X)) from
      fun x y h => Subtype.ext (hi x.property y.property h))
  obtain ⟨g,hg,h⟩ := he.exists_measurable_extend
    (show Measurable (Subtype.val : S → X) from measurable_subtypeVal) (fun _ => inferInstance)
  exact ⟨g,hg,fun x hx => congrFun h (⟨x,hx⟩ : S)⟩

theorem kl_map_recover {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : X → Y} {g : Y → X} (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ᵐ x ∂P, g (f x) = x) (hq : ∀ᵐ x ∂Q, g (f x) = x) :
    klDiv (P.map f) (Q.map f) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le _ _ hf) ?_
  have he := klDiv_map_le (P.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf,Measure.map_map hg hf,
    Measure.map_congr (show g ∘ f =ᵐ[P] id from hp),
    Measure.map_congr (show g ∘ f =ᵐ[Q] id from hq),Measure.map_id,Measure.map_id] at he

theorem kl_map_injOn [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablySeparated Y]
    {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : X → Y} (hf : Measurable f) {S : Set X} (hs : MeasurableSet S) (hi : InjOn f S)
    (hp : ∀ᵐ x ∂P, x ∈ S) (hq : ∀ᵐ x ∂Q, x ∈ S) :
    klDiv (P.map f) (Q.map f) = klDiv P Q := by
  obtain ⟨g,hg,hg'⟩ := exists_recover_on_set hf hs hi
  exact kl_map_recover hf hg (hp.mono hg') (hq.mono hg')

end NonparametricBayes
