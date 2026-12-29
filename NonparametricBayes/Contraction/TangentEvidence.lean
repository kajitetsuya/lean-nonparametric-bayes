/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Evidence

/-! # Full-mass evidence inequalities without joint log measurability
GV (2017), Lemma 6.26, p. 143, Lemma 8.10, p. 200 and Lemma 8.21,
p. 208. Integrate a tangent inequality over the evidence failure event
before integrating over the prior. Only the weights need joint measurability.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- Each parameter can have a different cost function. No measurability
of its dependence on the parameter is needed. -/
theorem tangent_on_event_le {w g : X → ℝ≥0∞} (hg : Measurable g) {a b m v : ℝ≥0∞}
    (h : ∀ᵐ x ∂P, a+b ≤ g x + m*w x) (hm : m ≠ ∞)
    (hv : (∫⁻ x, g x ∂P) ≤ v) (E : Set X) :
    (a+b) * P E ≤ v + m * ∫⁻ x in E, w x ∂P := by
  calc
    _ = ∫⁻ _ in E, a+b ∂P := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in E, g x + m*w x ∂P := lintegral_mono_ae (ae_restrict_of_ae h)
    _ ≤ _ := by
      rw [lintegral_add_left hg, lintegral_const_mul' _ _ hm]
      exact add_le_add ((setLIntegral_le_lintegral E g).trans hv) le_rfl

/-- A family of lower affine bounds yields an exact full-witness-mass
tail inequality. The prior and sampling measure need only be finite.
The non-strict failure event requires positive witness mass. -/
theorem evidence_tangent_le {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W) (h0 : π W ≠ 0)
    {a b m c v : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞) (hb : b ≠ ∞)
    (hm : m ≠ ∞) (hc : m*c ≤ b)
    (h : ∀ θ ∈ W, ∀ E : Set X, (a+b) * P E ≤ v + m * ∫⁻ x in E, w x θ ∂P) :
    P {x | (∫⁻ θ, w x θ ∂π) ≤ c * π W} ≤ v/a := by
  let E := {x | (∫⁻ θ, w x θ ∂π) ≤ c * π W}
  have he : MeasurableSet E := measurableSet_le hw.lintegral_prod_right measurable_const
  have hi : (∫⁻ θ in W, ∫⁻ x in E, w x θ ∂P ∂π) ≤ c * π W * P E := by
    rw [← lintegral_lintegral_swap hw.aemeasurable, ← setLIntegral_const]
    refine setLIntegral_mono' he ?_
    intro x hx
    exact (setLIntegral_le_lintegral W (w x)).trans hx
  have hh : ((a+b) * P E) * π W ≤ (v + b * P E) * π W := by
    calc
      _ = ∫⁻ _ in W, (a+b) * P E ∂π := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ θ in W, v + m * ∫⁻ x in E, w x θ ∂P ∂π :=
        setLIntegral_mono' hW fun θ hθ => h θ hθ E
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ hm,
          add_mul v]
        apply add_le_add le_rfl
        calc
          _ ≤ m * (c * π W * P E) := mul_le_mul' le_rfl hi
          _ = m*c * P E * π W := by ac_rfl
          _ ≤ _ := mul_le_mul' (mul_le_mul' hc le_rfl) le_rfl
  have hj := (ENNReal.mul_le_mul_iff_left h0 (measure_ne_top _ _)).mp hh
  rw [add_mul] at hj
  have hk := ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hb (measure_ne_top _ _)) hj
  exact (ENNReal.le_div_iff_mul_le (.inl ha) (.inl hat)).mpr ((mul_comm _ _).le.trans hk)

/-- The strict failure event allows a zero-mass witness. -/
theorem measure_lintegral_lt_le_of_tangent {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W)
    {a b m c v : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞) (hb : b ≠ ∞)
    (hm : m ≠ ∞) (hc : m*c ≤ b)
    (h : ∀ θ ∈ W, ∀ E : Set X, (a+b) * P E ≤ v + m * ∫⁻ x in E, w x θ ∂P) :
    P {x | (∫⁻ θ, w x θ ∂π) < c * π W} ≤ v/a := by
  by_cases h0 : π W = 0
  · simp [h0]
  refine le_trans (measure_mono ?_)
    (evidence_tangent_le hw hW h0 ha hat hb hm hc h)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.le

end NonparametricBayes
