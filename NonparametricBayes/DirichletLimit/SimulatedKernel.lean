/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.KieferRates

/-! # The actual conditional kernel under an independent data law
GV (2017), Theorem 12.5, pp. 366–367, Disintegrate a measurable simulator at a statistic of arbitrary observed data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {A B X Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    [MeasurableSpace Ω] {μ : Measure A} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure X} [IsProbabilityMeasure Q]

def generated (P : Measure Ω) (F : X → Ω → B) : Kernel X B :=
  (Kernel.id ×ₖ Kernel.const X P).map (Function.uncurry F)

theorem generated_apply {F : X → Ω → B} (hf : Measurable (Function.uncurry F)) (x : X) :
    generated P F x = P.map (F x) := by
  rw [generated,Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hf measurable_prodMk_left]
  rfl

theorem isMarkovKernel_generated {F : X → Ω → B} (hf : Measurable (Function.uncurry F)) :
    IsMarkovKernel (generated P F) := by
  constructor
  intro x
  rw [generated_apply hf]
  exact (Measure.isProbabilityMeasure_map_iff (hf.comp measurable_prodMk_left).aemeasurable).mpr
    inferInstance

theorem map_prod_eq_compProd_generated {F : X → Ω → B} (hf : Measurable (Function.uncurry F))
    {Z : A → X} (hz : MeasurePreserving Z μ Q) :
    (μ.prod P).map (fun z => (Z z.1,F (Z z.1) z.2)) = Q ⊗ₘ generated P F := by
  have hp := hz.prod (MeasurePreserving.id P)
  let g := fun z : X × Ω => (z.1,F z.1 z.2)
  have hg : Measurable g := measurable_fst.prodMk hf
  have h : (μ.prod P).map (fun z => (Z z.1,F (Z z.1) z.2)) = (Q.prod P).map g := by
    rw [← hp.map_eq,Measure.map_map hg hp.measurable]
    rfl
  have := isMarkovKernel_generated (P := P) hf
  rw [h]
  ext s hs
  rw [Measure.map_apply hg hs,Measure.prod_apply (hs.preimage hg),Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [generated_apply hf,Measure.map_apply
    (show Measurable (F x) from hf.comp measurable_prodMk_left) (hs.preimage measurable_prodMk_left)]
  rfl

theorem exists_generated_dp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : UnitTime × ℝ≥0 → Ω → ℝ} {F : Generator Ω} {α : Measure ℝ} [IsFiniteMeasure α]
    (h : Approximates α P K F) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ Q : Measure Draw, ∃ _ : IsProbabilityMeasure Q,
      IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q ∧ generated P (F n) x = Q := by
  obtain ⟨M,hM,h₁,h₂⟩ := h.posterior hn x
  exact ⟨M,hM,h₁,(generated_apply (h.2 _ hn).1 x).trans h₂.map_eq⟩

end NonparametricBayes.KieferCoupling
