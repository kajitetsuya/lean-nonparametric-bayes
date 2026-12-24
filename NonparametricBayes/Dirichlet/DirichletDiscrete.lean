/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DiscreteLaw
public import NonparametricBayes.Dirichlet.Sethuraman

/-! # Almost sure discreteness of the Dirichlet process
GV (2017), Theorem 4.14, p. 73. The diagonal hypothesis is used to
transfer the countable-support event between probability laws.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Every Dirichlet process is concentrated on the measurable set of
countably supported probabilities, for any base on a space with measurable
diagonal. No assumption on the atoms of the base is needed. -/
theorem IsDirichletProcess.ae_countablySupported (h : IsDirichletProcess α D) :
    ∀ᵐ p ∂D, CountablySupported p := by
  let H := (α univ)⁻¹ • α
  have hp : IsProbabilityMeasure H :=
    ⟨by unfold H; rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 (measure_ne_top _ _)]⟩
  have hd := isDirichletProcess_gammaStickLaw (H := H) h.1 rfl
  rw [h.unique hd, gammaStickLaw, ae_map_iff
    (measurable_streamDraw measurable_gammaBreak measurable_snd.snd).aemeasurable
    measurableSet_countablySupported]
  apply Filter.Eventually.of_forall
  intro z
  let x := fun i => (z i).2.2
  exact ⟨range x, countable_range x, seriesDraw_compl_range x (stickMass (gammaBreak ∘ z)) 0⟩

end NonparametricBayes
