/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWeightEvidence

/-! # Log-moment control of evidence on a data event
Bhattacharya, Pati, and Yang (2019), Theorem 3.1, pp. 46–47.
Retain the linear term in the tangent inequality for later
comparison to a second, random, integrated likelihood.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞} {A W : Set Θ}

theorem LogWeightBudget.event_le {f : X → ℝ≥0∞} {u D v : ℝ}
    (h : LogWeightBudget P f u (ENNReal.ofReal v)) (hd : 0 < D) (E : Set X) :
    ENNReal.ofReal (1 + 2/D) * P E ≤ ENNReal.ofReal (v/D^2) +
      ENNReal.ofReal (2/D * Real.exp (u+D)) * ∫⁻ x in E, f x ∂P := by
  obtain ⟨g,b,hg,hu,he,hv⟩ := h
  let a := fun x => ENNReal.ofReal ((g x-b)^2)
  have ha : Measurable a := by unfold a;fun_prop
  have hb : 0 ≤ 2/D := by positivity
  rw [ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos hd)]
  have hh : (∫⁻ x, a x / ENNReal.ofReal (D^2) ∂P) ≤ ENNReal.ofReal v / ENNReal.ofReal (D^2) := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ ha]
    exact mul_le_mul' hv le_rfl
  refine tangent_on_event_le (g := fun x => a x / ENNReal.ofReal (D^2))
    (ha.div measurable_const) ?_ ENNReal.ofReal_ne_top hh E
  filter_upwards [he] with x hx
  have hs := ENNReal.ofReal_le_ofReal
    (centered_tangent_le (by norm_num : (1:ℝ) ≤ 2) hd hu (g x))
  rw [Real.rpow_two,Real.rpow_two,sq_abs,ENNReal.ofReal_add zero_le_one hb,ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_div_of_pos (sq_pos_of_pos hd),
    ENNReal.ofReal_mul' (Real.exp_pos _).le] at hs
  rw [hx]
  exact hs

theorem witness_event_le [IsFiniteMeasure P]
    (hw : Measurable (Function.uncurry w)) (hW : MeasurableSet W) (hp : π W ≠ 0)
    {u D v B T : ℝ} (hd : 0 < D) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (h : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) u (ENNReal.ofReal v))
    (E : Set X)
    (he : (∫⁻ x in E, ∫⁻ θ in W, w x θ ∂π ∂P) ≤ ENNReal.ofReal B * π W)
    (ht : v/D^2 + 2/D * Real.exp (u+D) * B ≤ (1+2/D)*T) :
    P E ≤ ENNReal.ofReal T := by
  let c := ENNReal.ofReal (1+2/D)
  let m := ENNReal.ofReal (2/D * Real.exp (u+D))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_le_mul_iff_left hp (measure_ne_top _ _)).mp
  apply (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ← mul_assoc]
  calc
    _ = ∫⁻ _ in W, c * P E ∂π := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ θ in W, ENNReal.ofReal (v/D^2) + m * ∫⁻ x in E, w x θ ∂P ∂π :=
      setLIntegral_mono' hW fun θ hθ => (h θ hθ).event_le hd E
    _ ≤ (ENNReal.ofReal (v/D^2) + m * ENNReal.ofReal B) * π W := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_lintegral_swap hw.aemeasurable, add_mul, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul' le_rfl he)
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      unfold m c
      rw [← ENNReal.ofReal_mul' hb,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht

end NonparametricBayes
