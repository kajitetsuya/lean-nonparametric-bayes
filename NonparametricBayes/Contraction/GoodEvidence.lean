/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Residual
public import NonparametricBayes.Testing.ShellRisk

/-! # Exponential posterior tails on the good-evidence set
GV (2017), Theorems 8.19–8.20, p. 207. Applying Markov only on this
set avoids multiplying the probability of evidence failure by a diverging factor.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

omit [IsFiniteMeasure π] [IsMarkovKernel K] in
theorem le_restrict_density {Z : X → ℝ≥0∞} (hl : P.withDensity Z ≤ K ∘ₘ π)
    (G : Set X) : (P.restrict G).withDensity Z ≤ K ∘ₘ π := by
  refine le_trans ?_ hl
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self) le_rfl

theorem tail_on_good_le {Z f : X → ℝ≥0∞} (hf : Measurable f)
    {z r u : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hg : (∫⁻ x in {x | z ≤ Z x}, f x ∂P) ≤ r*u) :
    P {x | r ≤ f x} ≤ P {x | Z x < z} + u := by
  let G := {x | z ≤ Z x}
  have h := meas_ge_le_lintegral_div (μ := P.restrict G) hf.aemeasurable hr hrt
  rw [Measure.restrict_apply (measurableSet_le measurable_const hf)] at h
  have h1 := h.trans (ENNReal.div_le_div_right hg _)
  rw [mul_comm, ENNReal.mul_div_cancel_right hr hrt] at h1
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl h1))
  intro x hx
  rcases lt_or_ge (Z x) z with h'|h'
  · exact Or.inl h'
  exact Or.inr ⟨hx,h'⟩

theorem IsPosterior.tail_residual_le (hR : IsPosterior π K R) {A : Set Θ}
    (ha : MeasurableSet A) {Z : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z r u : ℝ≥0∞} (hz : z ≠ 0) (hzt : z ≠ ∞) (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hm : π A ≤ z * (r*u)) :
    P {x | r ≤ R x A} ≤ P {x | Z x < z} + u := by
  apply tail_on_good_le (R.measurable_coe ha) hr hrt
  refine (hR.risk_residual_le ha hZ (le_restrict_density hl _) hz hzt).trans ?_
  rw [Measure.restrict_apply (measurableSet_lt hZ measurable_const)]
  have he : {x | Z x < z} ∩ {x | z ≤ Z x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (show Z x < z from hx.1).not_ge hx.2
  rw [he,measure_empty,zero_add]
  refine (mul_le_mul' le_rfl hm).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel hz hzt,one_mul]

end NonparametricBayes
