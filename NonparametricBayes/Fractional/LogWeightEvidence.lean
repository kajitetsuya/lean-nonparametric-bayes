/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.FullEvidence

/-! # Evidence for unnormalized weights
GV (2017), Lemma 8.37, p. 221. The logarithmic observable may
depend on the parameter without being jointly measurable. Each
one-sided location budget may include a negative expected log ratio.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- A log-weight witness with a free center (typically the expected
negative log weight) and a centered second-moment bound. -/
def LogWeightBudget (P : Measure X) (w : X → ℝ≥0∞) (u : ℝ) (v : ℝ≥0∞) : Prop :=
  ∃ (g : X → ℝ) (b : ℝ), Measurable g ∧ b ≤ u ∧
    (∀ᵐ x ∂P, w x = ENNReal.ofReal (Real.exp (-g x))) ∧
    (∫⁻ x, ENNReal.ofReal ((g x-b)^2) ∂P) ≤ v

theorem log_weight_evidence_le {P : Measure X} [IsFiniteMeasure P]
    {π : Measure Θ} [IsFiniteMeasure π] {w : X → Θ → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {W : Set Θ} (hW : MeasurableSet W) (hp : π W ≠ 0)
    {u D : ℝ} (hd : 0 < D) {v : ℝ≥0∞}
    (hm : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) u v) :
    P {x | (∫⁻ θ, w x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-(u+D))) * π W} ≤
      v / ENNReal.ofReal (D^2) := by
  have hb : 0 ≤ 2/D := by positivity
  let m := ENNReal.ofReal (2/D * Real.exp (u+D))
  have hc : m * ENNReal.ofReal (Real.exp (-(u+D))) ≤ ENNReal.ofReal (2/D) := by
    unfold m
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_assoc,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,mul_one]
  conv_rhs => rw [← div_one (v / _)]
  refine evidence_tangent_le hw hW hp one_ne_zero ENNReal.one_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hc ?_
  intro θ hθ E
  obtain ⟨g,b,hg,hu,he,hv⟩ := hm θ hθ
  let f := fun x => ENNReal.ofReal ((g x-b)^2)
  have hf : Measurable f := by unfold f;fun_prop
  have hh : (∫⁻ x, f x / ENNReal.ofReal (D^2) ∂P) ≤ v / ENNReal.ofReal (D^2) := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hf]
    exact mul_le_mul' hv le_rfl
  refine tangent_on_event_le (g := fun x => f x / ENNReal.ofReal (D^2))
    (hf.div measurable_const) ?_ ENNReal.ofReal_ne_top hh E
  filter_upwards [he] with x hx
  have hs := ENNReal.ofReal_le_ofReal
    (centered_tangent_le (by norm_num : (1:ℝ) ≤ 2) hd hu (g x))
  rw [Real.rpow_two,Real.rpow_two,sq_abs,ENNReal.ofReal_add zero_le_one hb,ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_div_of_pos (sq_pos_of_pos hd),
    ENNReal.ofReal_mul' (Real.exp_pos _).le] at hs
  rw [hx]
  exact hs

end NonparametricBayes
