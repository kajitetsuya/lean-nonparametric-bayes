/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWeightEvidence
public import NonparametricBayes.Contraction.BandCosts
public import NonparametricBayes.Contraction.Testing

/-! # Posterior risk under unnormalized weights
GV (2017), Theorem 8.36, pp. 220–221. The alternatives under
the true law can have masses larger than one. Normalizers need
only be finite almost everywhere under the external law.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞}

theorem expected_weight_risk_le (hw : Measurable (Function.uncurry w))
    (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    {A : Set Θ} (ha : MeasurableSet A) {z : ℝ≥0∞} (hz : z ≠ 0)
    {a : X → ℝ≥0∞} (hm : Measurable a) (hb : ∀ x, a x ≤ 1) :
    (∫⁻ x, updateKernel π w hw F x A ∂P) ≤ (∫⁻ x, a x ∂P) +
      P {x | (∫⁻ θ, w x θ ∂π) ≤ z} + z⁻¹ *
        ∫⁻ θ in A, ∫⁻ x, 1-a x ∂P.withDensity (fun x => w x θ) ∂π := by
  let E := {x | (∫⁻ θ, w x θ ∂π) ≤ z}
  let B := {x | ¬ (∫⁻ θ, w x θ ∂π) < ∞}
  have hZ : Measurable (fun x => ∫⁻ θ, w x θ ∂π) := hw.lintegral_prod_right
  have hE : MeasurableSet E := measurableSet_le hZ measurable_const
  have hB : MeasurableSet B := (measurableSet_lt hZ measurable_const).compl
  have h0 : P B = 0 := ae_iff.mp hf
  have he : P (E ∪ B) ≤ P E :=
    (measure_union_le _ _).trans_eq (by rw [h0,add_zero])
  have hg : Measurable (fun x => 1 - a x) := measurable_const.sub hm
  have h := expected_update_le (P := P) (π := π) (fun x => F x) hw ha hm hg
    (fun x => (add_tsub_cancel_of_le (hb x)).ge) (hE.union hB) hz
    (fun _ hx => (lt_of_not_ge (not_or.mp hx).1).le)
    (fun _ hx => not_not.mp (not_or.mp hx).2)
  refine h.trans (add_le_add (add_le_add le_rfl he) (mul_le_mul' le_rfl ?_))
  apply lintegral_mono
  intro θ
  have hθ : Measurable (fun x => w x θ) := hw.comp measurable_prodMk_right
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul P hθ hg]
  exact le_of_eq (lintegral_congr fun _ => mul_comm _ _)

theorem weighted_countable_risk_le (hw : Measurable (Function.uncurry w))
    (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    {A : Set Θ} (ha : MeasurableSet A) {z : ℝ≥0∞} (hz : z ≠ 0)
    (U : ℕ → Set Θ) (hu : ∀ j, MeasurableSet (U j)) (hc : A ⊆ ⋃ j, U j)
    {α β : ℕ → ℝ≥0∞}
    (ht : ∀ j, Testable P (fun θ => P.withDensity (fun x => w x θ)) (U j) (α j) (β j)) :
    (∫⁻ x, updateKernel π w hw F x A ∂P) ≤ (∑' j, α j) +
      P {x | (∫⁻ θ, w x θ ∂π) ≤ z} + z⁻¹ * ∑' j, β j * π (U j) := by
  obtain ⟨a,hm,hb,hs,he⟩ := exists_simultaneous_tests ht
  refine (expected_weight_risk_le hw F hf ha hz hm hb).trans
    (add_le_add (add_le_add hs le_rfl) (mul_le_mul' le_rfl ?_))
  have h :=
      integrated_cover_miss_le (f := fun θ => ∫⁻ x, 1-a x ∂P.withDensity (fun x => w x θ))
        (hc.trans subset_union_right) MeasurableSet.empty hu
    (fun _ hh => (notMem_empty _ hh).elim) he (π := π)
  rwa [measure_empty,zero_add] at h

theorem weighted_residual_risk_le (hw : Measurable (Function.uncurry w))
    (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    {A : Set Θ} (ha : MeasurableSet A) {z : ℝ≥0∞} (hz : z ≠ 0) :
    (∫⁻ x, updateKernel π w hw F x A ∂P) ≤ P {x | (∫⁻ θ, w x θ ∂π) ≤ z} +
      z⁻¹ * ∫⁻ θ in A, ∫⁻ x, w x θ ∂P ∂π := by
  have h := expected_weight_risk_le hw F hf ha hz (a := fun _ => 0)
    measurable_const (fun _ => zero_le)
  simpa only [lintegral_zero,zero_add,tsub_zero,lintegral_one,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

end NonparametricBayes
