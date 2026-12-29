/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Reuse a prescribed first marginal in a coupling
Ray and van der Vaart, EJS 15 (2021), Theorem 3, pp. 2228–2229. Only the simulated output must be standard Borel.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval
variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    [StandardBorelSpace B] [Nonempty B]

theorem exists_pair_simulator (μ : Measure (A × B)) [IsProbabilityMeasure μ] :
    ∃ f : A × I → B, Measurable f ∧
      (μ.fst.prod (volume : Measure I)).map (fun z => (z.1,f z)) = μ := by
  obtain ⟨f,hf,hk⟩ := Kernel.exists_measurable_map_eq_unitInterval μ.condKernel
  refine ⟨Function.uncurry f,hf,?_⟩
  refine Eq.trans ?_ (μ.disintegrate μ.condKernel)
  ext s hs
  have hg := hs.preimage (measurable_fst.prodMk hf)
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs,Measure.prod_apply hg,Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  have hm : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [← hk a,Measure.map_apply hm (hs.preimage measurable_prodMk_left)]
  rfl

theorem exists_simulate_on_product {μ : Measure (A × B)} [IsProbabilityMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A}
    (hx : Measurable X) (hl : P.map X = μ.fst) :
    ∃ f : Ω × I → B, Measurable f ∧
      (P.prod (volume : Measure I)).map (fun z => (X z.1,f z)) = μ := by
  obtain ⟨g,hg,he⟩ := exists_pair_simulator μ
  have h : MeasurePreserving X P μ.fst := ⟨hx,hl⟩
  have hp := h.prod (MeasurePreserving.id (volume : Measure I))
  refine ⟨g ∘ Prod.map X id,hg.comp hp.measurable,?_⟩
  rw [← hp.map_eq,Measure.map_map (measurable_fst.prodMk hg) hp.measurable] at he
  exact he

theorem exists_simulate_pair {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → A} {Y : Ω' → A} {Z : Ω' → B}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z) (hl : P.map X = Q.map Y) :
    ∃ f : Ω × I → B, Measurable f ∧
      (P.prod (volume : Measure I)).map (fun z => (X z.1,f z)) =
        Q.map (fun ω => (Y ω,Z ω)) := by
  let μ := Q.map (fun ω => (Y ω,Z ω))
  have hm : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hy.prodMk hz).aemeasurable).mpr inferInstance
  have he : μ.fst = Q.map Y := by
    unfold μ
    rw [Measure.fst,Measure.map_map measurable_fst (hy.prodMk hz)]
    rfl
  exact exists_simulate_on_product hx (hl.trans he.symm)

end NonparametricBayes.KieferCoupling
