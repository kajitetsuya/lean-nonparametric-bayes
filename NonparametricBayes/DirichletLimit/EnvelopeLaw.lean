/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.OuterPosterior
public import Mathlib.Probability.StrongLaw

/-! # Almost-sure decay for a random envelope penalty
GV (2017), Theorem 12.2. An integrable envelope suffices for negligible
prior contamination once the bootstrap theorem has been supplied.
The joint mean is computed before any outer limit is taken.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open scoped Topology
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X} {G : X → ℝ}

/-- The first `n` observations. -/
def row (Z : ℕ → Ω → X) (n : ℕ) (ω : Ω) : Fin n → X := fun i => Z i ω

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem ae_tendsto_empirical (hme : ∀ i, MeasurePreserving (Z i) μ P) (hind : iIndepFun Z μ)
    (hg : Measurable G) (hi : Integrable G P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empirical G (row Z n ω)) atTop (𝓝 (∫ x, G x ∂P)) := by
  let U := fun n => G ∘ Z n
  have he (i) : IdentDistrib (U i) G μ P := by
    refine ⟨(hg.comp (hme i).measurable).aemeasurable,hg.aemeasurable,?_⟩
    rw [show U i = G ∘ Z i from rfl,← Measure.map_map hg (hme i).measurable,(hme i).map_eq]
  have hl := hind.comp (fun _ => G) (fun _ => hg)
  have h := strong_law_ae_real U ((hme 0).integrable_comp_of_integrable hi)
    (fun _ _ h => hl.indepFun h) (fun i => (he i).trans (he 0).symm)
  rw [← (he 0).integral_eq]
  filter_upwards [h] with ω hω
  exact hω.congr fun n => by rw [Finset.sum_range,div_eq_inv_mul];rfl

omit [IsFiniteMeasure α] [IsProbabilityMeasure D] in
theorem tendsto_penalty {x : ∀ n, Fin n → X} {b : ℝ}
    (h : Tendsto (fun n => empirical G (x n)) atTop (𝓝 b)) :
    Tendsto (fun n => penalty α D G (x n)) atTop (𝓝 0) := by
  have ht := (tendsto_beta_perturbation_const (a := α.real univ) measureReal_nonneg
    (show (0:ℝ) ≤ 1 by norm_num)).mul (h.const_add (center D G))
  rw [zero_mul] at ht
  refine ht.congr fun n => ?_
  unfold penalty charge allowance
  ring

theorem measurable_penalty (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (hg : Measurable G) (hme : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable (fun ω => penalty α D G (row Z n ω)) := by
  unfold penalty charge allowance empirical row
  fun_prop

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem ae_tendsto_penalty (α : Measure X)
    (D : Measure (ProbabilityMeasure X))
    (hme : ∀ i, MeasurePreserving (Z i) μ P) (hind : iIndepFun Z μ)
    (hg : Measurable G) (hi : Integrable G P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => penalty α D G (row Z n ω)) atTop (𝓝 0) :=
  (ae_tendsto_empirical hme hind hg hi).mono fun _ h => tendsto_penalty h

end NonparametricBayes.BridgeLimit
