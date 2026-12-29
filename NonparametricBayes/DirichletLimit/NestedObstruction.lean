/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SingleDraw

/-! # Conditional bootstrap rows cannot have one common draw
GV (2017), Theorem 12.5, p. 366, at zero prior mass. Any positive
multiplicative factor in the second base leads to the same
contradiction. It suffices for two observations to disagree
with positive probability on one measurable set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → X}
    {F : Ω → ProbabilityMeasure X} {R : Kernel X (ProbabilityMeasure X)} [IsMarkovKernel R]
    {Q : Kernel (X × X) (ProbabilityMeasure X)} [IsMarkovKernel Q]

theorem not_conditional_nested_obstruction (hz : Measurable Z) (hw : Measurable W)
    {S : Set X} (hs : MeasurableSet S) (hd : 0 < P ((Z ⁻¹' S) \ (W ⁻¹' S)))
    (hR : ∀ x, IsDirichletProcess (Measure.dirac x) (R x))
    {c : ℝ≥0} (hc : 0 < c) (hQ : ∀ z, IsDirichletProcess
      (c • (Measure.dirac z.1 + Measure.dirac z.2)) (Q z))
    (hf : Measurable F) (h₁ : Conditional P Z F R) :
    ¬ Conditional P (fun ω => (Z ω,W ω)) F Q := by
  intro h₂
  let A := Z ⁻¹' S
  let B := W ⁻¹' S
  have ha : MeasurableSet A := hz hs
  have hb : MeasurableSet B := hw hs
  have h₃ := conditional_integral h₁ hz hf hs hs
    (show Measurable (S.indicator (1 : X → ℝ≥0∞)) from measurable_const.indicator hs)
    (fun z => lintegral_measure_eq_indicator_one hs (hR z))
  let f : X × X → ℝ≥0∞ := fun z => (S.indicator 1 z.1+S.indicator 1 z.2)/2
  have hm : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hs
  have hm' : Measurable f := ((hm.comp measurable_fst).add (hm.comp measurable_snd)).div_const _
  have h₄ := conditional_integral h₂ (hz.prodMk hw) hf (measurable_fst hs) hs hm'
    (fun z => lintegral_measure_eq_indicator hs hc (hQ z))
  have he : (∫⁻ ω in A, S.indicator 1 (Z ω) ∂P) =
      ∫⁻ ω in A, (S.indicator 1 (Z ω)+S.indicator 1 (W ω))/2 ∂P := h₃.symm.trans h₄
  change (∫⁻ ω in A, A.indicator 1 ω ∂P) =
    ∫⁻ ω in A, (A.indicator 1 ω+B.indicator 1 ω)/2 ∂P at he
  simp only [div_eq_mul_inv] at he
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero : (2:ℝ≥0∞)⁻¹ ≠ ∞),
    lintegral_add_left (show Measurable (A.indicator (1 : Ω → ℝ≥0∞))
      from measurable_const.indicator ha),lintegral_indicator_one ha,
    lintegral_indicator_one hb,Measure.restrict_apply ha,Measure.restrict_apply hb,inter_self,
    inter_comm B A] at he
  have hx := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_inv,ENNReal.toReal_ofNat] at hx
  have hq : P (A ∩ B) = P A :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by linarith)
  have he' := measure_inter_add_sdiff A hb (μ := P)
  rw [hq] at he'
  exact hd.not_ge ((ENNReal.add_le_add_iff_left (measure_ne_top P A)).mp
    (he'.trans_le (add_zero _).symm.le))

end NonparametricBayes.BridgeLimit
