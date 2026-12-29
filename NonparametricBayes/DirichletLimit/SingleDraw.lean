/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessCovariance

/-! # An obstruction to a single posterior variable for two nested samples
GV (2017), Theorem 12.5, p. 366. Conditional expectations of a single
bounded coordinate have to agree on every first-observation event.
Already the first two Bayesian bootstrap rows violate this test.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} {F : Ω → ProbabilityMeasure Y}
    {R : Kernel X (ProbabilityMeasure Y)} [IsMarkovKernel R]

def Conditional (P : Measure Ω) (Z : Ω → X) (F : Ω → ProbabilityMeasure Y)
    (R : Kernel X (ProbabilityMeasure Y)) :=
  P.map (fun ω => (Z ω,F ω)) = P.map Z ⊗ₘ R

theorem conditional_integral
    (h : Conditional P Z F R) (hz : Measurable Z) (hf : Measurable F)
    {B : Set X} (hb : MeasurableSet B) {S : Set Y} (hs : MeasurableSet S)
    {p : X → ℝ≥0∞} (hp : Measurable p)
    (hm : ∀ x, (∫⁻ f : ProbabilityMeasure Y, (f : Measure Y) S ∂R x) = p x) :
    (∫⁻ ω in Z ⁻¹' B, (F ω : Measure Y) S ∂P) =
      ∫⁻ ω in Z ⁻¹' B, p (Z ω) ∂P := by
  let g := fun z : X × ProbabilityMeasure Y => (z.2 : Measure Y) S
  have hg : Measurable g := (Measure.measurable_coe hs).comp
    (measurable_subtypeVal.comp measurable_snd)
  have h₁ := lintegral_map (hg.indicator (measurable_fst hb)) (hz.prodMk hf) (μ := P)
  rw [show P.map (fun ω => (Z ω,F ω)) = _ from h,Measure.lintegral_compProd
    (hg.indicator (measurable_fst hb))] at h₁
  have h₂ : ∀ x, (∫⁻ f, (Prod.fst ⁻¹' B).indicator g (x,f) ∂R x) = B.indicator p x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [g,Set.indicator,mem_preimage,hx,ite_true]
      exact hm x
    simp [Set.indicator,hx]
  simp_rw [h₂] at h₁
  rw [lintegral_map (hp.indicator hb) hz] at h₁
  rw [← lintegral_indicator (hz hb),← lintegral_indicator (hz hb)]
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · apply lintegral_congr;intro ω
    by_cases hw : Z ω ∈ B <;> simp [Set.indicator,hw,g]
  apply lintegral_congr;intro ω
  by_cases hw : Z ω ∈ B <;> simp [Set.indicator,hw]

theorem lintegral_measure_eq_indicator_one {x : Y} {S : Set Y} (hs : MeasurableSet S)
    {D : Measure (ProbabilityMeasure Y)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess (Measure.dirac x) D) :
    (∫⁻ f : ProbabilityMeasure Y, (f : Measure Y) S ∂D) = S.indicator 1 x := by
  rw [h.mean_eq hs,Measure.dirac_apply' _ hs,measure_univ,div_one]

theorem lintegral_measure_eq_indicator {x y : Y} {S : Set Y} (hs : MeasurableSet S)
    {D : Measure (ProbabilityMeasure Y)} [IsProbabilityMeasure D]
    {c : ℝ≥0} (hc : 0 < c)
    (h : IsDirichletProcess (c • (Measure.dirac x+Measure.dirac y)) D) :
    (∫⁻ f : ProbabilityMeasure Y, (f : Measure Y) S ∂D) =
      (S.indicator 1 x+S.indicator 1 y)/2 := by
  rw [h.mean_eq hs,← Measure.coe_nnreal_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness),add_apply,
    add_apply,Measure.dirac_apply' _ hs,Measure.dirac_apply' _ hs,measure_univ,
    measure_univ,one_add_one_eq_two]

end NonparametricBayes.BridgeLimit
