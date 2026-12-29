/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PriorMass
public import NonparametricBayes.Contraction.Evidence

/-!
# Lower tails of arbitrary experiment likelihoods

GV (2017), (8.19) and Lemma 8.21, pp. 207–208. Use a prior reserve and
pointwise Markov bounds instead of a logarithm of an averaged likelihood.
This also gives a result for moment orders strictly below one.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A polynomial likelihood lower-tail bound for every positive real order.
Absolute continuity is required in the direction from truth to candidate only. -/
theorem measure_setOf_lt_le_centeredLogMoment (hf : FiniteKL P Q) {u D k : ℝ}
    (hu : (kl P Q).toReal ≤ u) (hD : 0 < D) (hk : 0 < k) :
    P {x | Q.rnDeriv P x < ENNReal.ofReal (Real.exp (-(u + D)))} ≤
      centeredLogMoment P Q k hf / ENNReal.ofReal (D ^ k) := by
  have hm : Measurable (fun x => ENNReal.ofReal (|llr P Q x - (kl P Q).toReal| ^ k)) :=
    (Real.continuous_rpow_const hk.le).measurable.comp
      (continuous_abs.measurable.comp
        ((measurable_llr P Q).sub (measurable_const (a := (kl P Q).toReal)))) |>.ennreal_ofReal
  refine le_trans ?_ (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD k)).ne' ENNReal.ofReal_ne_top)
  apply measure_mono_ae
  filter_upwards [exp_neg_llr (absolutelyContinuous_finiteKL hf)] with x hx
  intro h
  change Q.rnDeriv P x < _ at h
  have hh : Real.exp (-llr P Q x) < Real.exp (-(u + D)) := by
    rw [show Real.exp (-llr P Q x) = _ from hx]
    exact (ENNReal.toReal_lt_of_lt_ofReal h)
  have hl := Real.exp_lt_exp.mp hh
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow hD.le _ hk.le
  exact le_trans (by linarith : D ≤ llr P Q x - (kl P Q).toReal) (le_abs_self _)

/-- An evidence bound for a measurable witness with a uniform centered moment
budget. No i.i.d. structure or common dominating measure of candidates is used.
The reserve is kept explicit to allow optimization of the constants. -/
theorem evidence_failure_le_of_moments {π : Measure Θ} [SFinite π]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hw : Measurable (Function.uncurry (fun x θ => (q θ).rnDeriv P x)))
    {W : Set Θ} (hW : MeasurableSet W) {r d v : ℝ≥0∞} (hm : d + r ≤ π W)
    {u D k : ℝ} (hD : 0 < D) (hk : 0 < k)
    (h : ∀ θ ∈ W, ∃ hf : FiniteKL P (q θ),
      (kl P (q θ)).toReal ≤ u ∧ centeredLogMoment P (q θ) k hf ≤ v) :
    r * P {x | (∫⁻ θ, (q θ).rnDeriv P x ∂π) < ENNReal.ofReal (Real.exp (-(u+D))) * d} ≤
      (v / ENNReal.ofReal (D ^ k)) * π W := by
  apply (evidence_failure_mul_le P hw hm _).trans
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  obtain ⟨hf, hu, hv⟩ := h θ hθ
  exact (measure_setOf_lt_le_centeredLogMoment hf hu hD hk).trans (ENNReal.div_le_div_right hv _)

end NonparametricBayes
