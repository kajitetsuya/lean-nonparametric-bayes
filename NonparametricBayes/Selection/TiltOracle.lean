/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TiltCover

/-! # Exponential posterior bounds with explicit sieve escape
Han, arXiv:1704.07513v3, Theorem 2.3, PDF pp. 7–8. The untested mass is charged on
the actual signal space. Neither nesting nor a lattice of models
is needed. Every posterior version satisfies the same inequalities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {P : Measure X}
    [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K] {π : Measure Θ}
    [IsProbabilityMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]
    {A W S : Set Θ} {B T : ℝ}

def TiltWitness (P : Measure X) (K : Θ → Measure X) (π : Measure Θ) (W : Set Θ) (B T : ℝ) :=
  MeasurableSet W ∧ layerDecay T ≤ π W ∧
    ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ LogTilt P (K θ) r (r*B-T)

omit [IsProbabilityMeasure π] in
theorem TiltWitness.measure_setOf_lt_le_layerDecay (hw : TiltWitness P K π W B T) (θ) (hθ : θ ∈ W) :
    P {x | (K θ).rnDeriv P x < layerDecay B} ≤ layerDecay T := by
  obtain ⟨r,hr,h⟩ := hw.2.2 θ hθ
  exact h.measure_setOf_lt_le_layerDecay hr

theorem tilt_budget_eq (B T : ℝ) :
    layerDecay (B+2*T) = layerDecay B * (layerDecay T * layerDecay T) := by
  unfold layerDecay
  rw [← ENNReal.ofReal_mul (Real.exp_pos (-T)).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem IsPosterior.tilt_escape_le (hR : IsPosterior π K R) (ha : MeasurableSet A)
    (hw : TiltWitness P K π W B T) (hs : π A ≤ layerDecay (B+2*T)) :
    (∫⁻ x, R x A ∂P) ≤ 2*layerDecay T := by
  rw [two_mul]
  refine hR.risk_individual_le ha hw.1
      ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hw.2.1).ne'
    (show layerDecay B ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
    hw.measure_setOf_lt_le_layerDecay ?_
  rw [tilt_budget_eq] at hs
  exact hs.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hw.2.1))

theorem IsPosterior.lintegral_measure_le_add_layerDecay (hR : IsPosterior π K R)
    (ha : MeasurableSet A)
    (hw : TiltWitness P K π W B T) (hs : π Sᶜ ≤ layerDecay (B+2*T))
    {α : ℝ≥0∞} (ht : Testable P K (A ∩ S) α (2*layerDecay (B+2*T))) :
    (∫⁻ x, R x A ∂P) ≤ α + 4*layerDecay T := by
  rw [show α+4*layerDecay T = α+layerDecay T+3*layerDecay T by ring]
  refine hR.individual_tests_le ha hw.1
      ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hw.2.1).ne'
    (show layerDecay B ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
    hw.measure_setOf_lt_le_layerDecay ht ?_
  refine (add_le_add (mul_le_mul' le_rfl (show π A ≤ 1 from prob_le_one)) hs).trans
    (le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl hw.2.1)))
  rw [mul_one,tilt_budget_eq]
  exact le_of_eq (by ring)

theorem IsPosterior.lintegral_measure_le_layerDecay {I : Type*} [Countable I]
    (hR : IsPosterior π K R)
    (ha : MeasurableSet A) (hw : TiltWitness P K π W B T) (hs : π Sᶜ ≤ layerDecay (B+2*T))
    (U : I → Set Θ) (a : I → ℝ) (hc : ∀ θ ∈ A ∩ S, ∃ i, θ ∈ U i)
    (ht : ∀ i, TiltCell P K (U i) (a i) (B+2*T)) (he : (∑' i, layerDecay (a i)) ≤ layerDecay T) :
    (∫⁻ x, R x A ∂P) ≤ 5*layerDecay T :=
  (hR.lintegral_measure_le_add_layerDecay ha hw hs (testable_tsum_layerDecay U a hc ht)).trans
    ((add_le_add he le_rfl).trans_eq (by ring))

end NonparametricBayes
