/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.TangentEvidence
public import NonparametricBayes.Contraction.Experiment
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Evidence under KL control alone
GV (2017), Lemma 6.26, p. 143. The full mass of the witness is retained
and the failure probability is at most (U+1)/T for joint KL at most U
and evidence exponent T. No variance or common support is required.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The nonnegative combination ℓ + exp(−ℓ) costs at most KL+1.
The inequality allows a singular part of the candidate. -/
theorem lintegral_ofReal_llr_le (hf : FiniteKL P Q) :
    (∫⁻ x, ENNReal.ofReal (llr P Q x + (Q.rnDeriv P x).toReal) ∂P) ≤
      ENNReal.ofReal ((kl P Q).toReal + 1) := by
  have hi := finiteKL_integrable_llr hf
  have hj : Integrable (fun x => (Q.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
  have hn : 0 ≤ᵐ[P] (fun x => llr P Q x + (Q.rnDeriv P x).toReal) := by
    filter_upwards [exp_neg_llr (absolutelyContinuous_finiteKL hf)] with x hx
    have hh := Real.add_one_le_exp (-llr P Q x)
    rw [show Real.exp (-llr P Q x) = _ from hx] at hh
    change 0 ≤ llr P Q x + (Q.rnDeriv P x).toReal
    linarith
  have he := ofReal_integral_eq_lintegral_ofReal (hi.add hj) hn
  simp only [Pi.add_apply] at he
  rw [← he, integral_add hi hj,
    Measure.integral_toReal_rnDeriv', probReal_univ, kl_toReal_eq_integral_llr P Q hf]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right (sub_le_self _ measureReal_nonneg) _)

/-- KL-only full-mass lower-tail estimate in an arbitrary experiment. -/
theorem evidence_full_kl_le {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X}
    [IsMarkovKernel K] {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W) (h0 : π W ≠ 0)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {T U : ℝ} (ht : 0 < T)
    (hm : ∀ θ ∈ W, FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ U) :
    P {x | (∫⁻ θ, w x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-T)) * π W} ≤
      ENNReal.ofReal (U+1) / ENNReal.ofReal T := by
  have hc : ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (Real.exp (-T)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  refine evidence_tangent_le hw hW h0 (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    ENNReal.one_ne_top ENNReal.ofReal_ne_top hc ?_
  intro θ hθ E
  obtain ⟨hf,hu⟩ := hm θ hθ
  have hg := ((measurable_llr P (K θ)).add (Measure.measurable_rnDeriv (K θ) P).ennreal_toReal).ennreal_ofReal
  refine tangent_on_event_le hg ?_ ENNReal.ofReal_ne_top
    ((lintegral_ofReal_llr_le hf).trans (ENNReal.ofReal_le_ofReal (add_le_add_left hu 1))) E
  filter_upwards [hV θ hθ, exp_neg_llr (absolutelyContinuous_finiteKL hf), (K θ).rnDeriv_lt_top P]
      with x hx hℓ hfin
  have he : w x θ = ENNReal.ofReal (Real.exp (-llr P (K θ) x)) := by
    rw [hx, show Real.exp (-llr P (K θ) x) = _ from hℓ, ENNReal.ofReal_toReal hfin.ne]
  rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add ht.le zero_le_one]
  have hh := Real.add_one_le_exp (-llr P (K θ) x)
  rw [show Real.exp (-llr P (K θ) x) = _ from hℓ] at hh
  have hn : 0 ≤ llr P (K θ) x + ((K θ).rnDeriv P x).toReal := by linarith
  rw [Pi.add_apply, ← ENNReal.ofReal_add hn (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hnn : 0 ≤ ((K θ).rnDeriv P x).toReal := ENNReal.toReal_nonneg
  linarith [Real.add_one_le_exp (T + -llr P (K θ) x)]

/-- The strict failure event allows a zero-mass witness. -/
theorem measure_lintegral_lt_le_of_kl {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X}
    [IsMarkovKernel K] {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {T U : ℝ} (ht : 0 < T)
    (hm : ∀ θ ∈ W, FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ U) :
    P {x | (∫⁻ θ, w x θ ∂π) < ENNReal.ofReal (Real.exp (-T)) * π W} ≤
      ENNReal.ofReal (U+1) / ENNReal.ofReal T := by
  by_cases h0 : π W = 0
  · simp [h0]
  refine le_trans (measure_mono ?_)
    (evidence_full_kl_le hw hW h0 hV ht hm)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.le

end NonparametricBayes
