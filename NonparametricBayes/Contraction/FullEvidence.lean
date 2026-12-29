/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.TangentEvidence
public import NonparametricBayes.Contraction.Experiment

/-! # Evidence at the full prior mass and all real moment orders k ≥ 1
GV (2017), Lemma 8.10, p. 200 and Lemma 8.21, p. 208.
There is no normalization of the restricted prior in the proof.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

/-- Combine the power tangent at one with the exponential tangent at zero. -/
theorem centered_tangent_le {k D u t : ℝ} (hk : 1 ≤ k) (hd : 0 < D) (ht : t ≤ u) (z : ℝ) :
    1 + k/D ≤ |z-t|^k / D^k + (k/D * Real.exp (u+D)) * Real.exp (-z) := by
  have hl := one_add_mul_self_le_rpow_one_add
    (s := |z-t|/D - 1) (by linarith [div_nonneg (abs_nonneg (z-t)) hd.le]) hk
  rw [add_sub_cancel, Real.div_rpow (abs_nonneg _) hd.le] at hl
  have hx : 1 + (D - |z-t|) ≤ Real.exp (u+D + -z) :=
    (show 1 + (D - |z-t|) ≤ u+D + -z + 1 by linarith [le_abs_self (z-t)]).trans
      (Real.add_one_le_exp _)
  rw [mul_assoc, ← Real.exp_add]
  have hp := mul_le_mul_of_nonneg_left hx (div_nonneg (by linarith : 0 ≤ k) hd.le)
  calc
    _ = (1 + k * (|z-t|/D - 1)) + k/D * (1 + (D - |z-t|)) := by field_simp; ring
    _ ≤ _ := add_le_add hl hp

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K]

/-- A jointly measurable version of the likelihood ratios is enough.
Only the witness laws need a centered log-moment bound. -/
theorem evidence_full_moment_le {w : X → Θ → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {W : Set Θ} (hW : MeasurableSet W) (h0 : π W ≠ 0)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {u D k : ℝ} (hd : 0 < D) (hk : 1 ≤ k) {v : ℝ≥0∞}
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ u ∧
      centeredLogMoment P (K θ) k hf ≤ v) :
    P {x | (∫⁻ θ, w x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-(u+D))) * π W} ≤
      v / ENNReal.ofReal (D^k) := by
  have hkp : 0 ≤ k := by linarith
  have hb := div_nonneg hkp hd.le
  let b := ENNReal.ofReal (k/D)
  let m := ENNReal.ofReal (k/D * Real.exp (u+D))
  have hc : m * ENNReal.ofReal (Real.exp (-(u+D))) ≤ b := by
    unfold m b
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  conv_rhs => rw [← div_one (v / _)]
  refine evidence_tangent_le hw hW h0 one_ne_zero ENNReal.one_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hc ?_
  intro θ hθ E
  obtain ⟨hf,hu,hv⟩ := hm θ hθ
  let g := fun x => ENNReal.ofReal (|llr P (K θ) x - (kl P (K θ)).toReal| ^ k)
  have hg : Measurable g :=
    (Real.continuous_rpow_const hkp).measurable.comp
      (continuous_abs.measurable.comp
        ((measurable_llr P (K θ)).sub (measurable_const (a := (kl P (K θ)).toReal)))) |>.ennreal_ofReal
  have hh : (∫⁻ x, g x / ENNReal.ofReal (D^k) ∂P) ≤ v / ENNReal.ofReal (D^k) := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hg]
    exact mul_le_mul' hv le_rfl
  refine tangent_on_event_le (g := fun x => g x / ENNReal.ofReal (D^k))
    (hg.div measurable_const) ?_ ENNReal.ofReal_ne_top hh E
  filter_upwards [hV θ hθ, exp_neg_llr (absolutelyContinuous_finiteKL hf), (K θ).rnDeriv_lt_top P]
      with x hx hℓ ht
  have he : w x θ = ENNReal.ofReal (Real.exp (-llr P (K θ) x)) := by
    rw [hx, show Real.exp (-llr P (K θ) x) = _ from hℓ, ENNReal.ofReal_toReal ht.ne]
  have hs := ENNReal.ofReal_le_ofReal (centered_tangent_le hk hd hu (llr P (K θ) x))
  rw [ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity : 0 < D^k),
    ENNReal.ofReal_mul' (Real.exp_pos _).le] at hs
  rw [he]
  exact hs

/-- The strict failure event allows a zero-mass witness. -/
theorem measure_lintegral_lt_le_of_moment {w : X → Θ → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {W : Set Θ} (hW : MeasurableSet W)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {u D k : ℝ} (hd : 0 < D) (hk : 1 ≤ k) {v : ℝ≥0∞}
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ u ∧
      centeredLogMoment P (K θ) k hf ≤ v) :
    P {x | (∫⁻ θ, w x θ ∂π) < ENNReal.ofReal (Real.exp (-(u+D))) * π W} ≤
      v / ENNReal.ofReal (D^k) := by
  by_cases h0 : π W = 0
  · simp [h0]
  refine le_trans (measure_mono ?_)
    (evidence_full_moment_le hw hW h0 hV hd hk hm)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.le

end NonparametricBayes
