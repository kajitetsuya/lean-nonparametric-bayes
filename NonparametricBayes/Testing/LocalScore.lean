/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.TestScore
public import NonparametricBayes.Divergence.Affinity

/-! # Local Hellinger comparison (GV 2017, Lemma D.2, p. 534)

The reference is chosen before the perturbation. No positivity on the supports
of the two centers is imposed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X]

/-- A measurable score against Q under the null P. -/
def comparison (P Q M : Measure X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (testScore (Real.sqrt (P.rnDeriv M x).toReal)
    (Real.sqrt (Q.rnDeriv M x).toReal))

theorem measurable_comparison (P Q M : Measure X) : Measurable (comparison P Q M) := by
  unfold comparison testScore
  fun_prop

theorem comparison_swap (P Q M : Measure X) (x : X) :
    comparison P Q M x * comparison Q P M x = 1 := by
  unfold comparison
  rw [← ENNReal.ofReal_mul (testScore_pos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).le,
    testScore_swap (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ENNReal.ofReal_one]

private theorem score_ennreal {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    6 * (ENNReal.ofReal (z^2) * ENNReal.ofReal (testScore a b)) +
      ENNReal.ofReal (a^2) + ENNReal.ofReal ((a-b)^2) ≤
      6 * ENNReal.ofReal (z^2) + ENNReal.ofReal (b^2) + 6 * ENNReal.ofReal ((a-z)^2) := by
  have hs := testScore_pos ha hb
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [h6, ← ENNReal.ofReal_mul (sq_nonneg z)]
  repeat' first | rw [← ENNReal.ofReal_mul (by positivity)] | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [sub_sq_comm a b, sub_sq_comm a z]
  exact sq_mul_testScore_le ha hb z

/-- The exact comparison inequality behind GV D.2, in extended values.
The integrator R may give positive mass to the common zero set of P and Q. -/
theorem lintegral_comparison_le {P Q R M : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [SigmaFinite M]
    (hp : P ≪ M) (hq : Q ≪ M) (hr : R ≪ M) :
    6 * (∫⁻ x, comparison P Q M x ∂R) + 1 + hellingerSq P Q ≤
      6 * 1 + 1 + 6 * hellingerSq P R := by
  let d := fun (A B : Measure X) (x : X) => ENNReal.ofReal
    ((Real.sqrt (A.rnDeriv M x).toReal - Real.sqrt (B.rnDeriv M x).toReal)^2)
  have hd (A B : Measure X) : Measurable (d A B) := by unfold d; fun_prop
  have h0 (A : Measure X) [IsProbabilityMeasure A] (h : A ≪ M) :
      (∫⁻ x, A.rnDeriv M x ∂M) = 1 := (Measure.lintegral_rnDeriv h).trans measure_univ
  have hs : Measurable (fun x => R.rnDeriv M x * comparison P Q M x) :=
    (Measure.measurable_rnDeriv _ _).mul (measurable_comparison _ _ _)
  have h₁ : Measurable (fun x => 6 * d P R x) := measurable_const.mul (hd _ _)
  have h :
      (∫⁻ x, 6 * (R.rnDeriv M x * comparison P Q M x) + P.rnDeriv M x + d P Q x ∂M) ≤
      ∫⁻ x, 6 * R.rnDeriv M x + Q.rnDeriv M x + 6 * d P R x ∂M := by
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top P M, Measure.rnDeriv_ne_top Q M,
      Measure.rnDeriv_ne_top R M] with x hpx hqx hrx
    have hy := score_ennreal (z := Real.sqrt (R.rnDeriv M x).toReal)
      (Real.sqrt_nonneg (P.rnDeriv M x).toReal) (Real.sqrt_nonneg (Q.rnDeriv M x).toReal)
    simp only [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpx,
      ENNReal.ofReal_toReal hqx, ENNReal.ofReal_toReal hrx] at hy
    exact hy
  rw [lintegral_add_right _ (hd P Q), lintegral_add_right _ (Measure.measurable_rnDeriv P M),
    lintegral_add_right _ h₁, lintegral_add_right _ (Measure.measurable_rnDeriv Q M),
    lintegral_const_mul _ hs, lintegral_const_mul _ (Measure.measurable_rnDeriv R M),
    lintegral_const_mul _ (hd P R), h0 P hp, h0 Q hq, h0 R hr] at h
  rw [← lintegral_rnDeriv_mul hr (measurable_comparison _ _ _).aemeasurable,
    hellingerSq_reference hp hq, hellingerSq_reference hp hr]
  exact h

/-- Exponential form suited to heterogeneous products. -/
theorem comparison_mean_le_exp {P Q R M : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [SigmaFinite M]
    (hp : P ≪ M) (hq : Q ≪ M) (hr : R ≪ M) :
    (∫⁻ x, comparison P Q M x ∂R) ≤ ENNReal.ofReal
      (Real.exp ((hellingerSq P R).toReal - (hellingerSq P Q).toReal / 6)) := by
  have hh := lintegral_comparison_le hp hq hr
  have hpr : hellingerSq P R ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have hpq : hellingerSq P Q ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have he : (∫⁻ x, comparison P Q M x ∂R) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top (by norm_num : (6:ℝ≥0∞) ≠ 0), top_add, top_add] at hh
    exact (show (6 * 1 + 1 + 6 * hellingerSq P R : ℝ≥0∞) ≠ ∞ by finiteness) (top_unique hh)
  have ht := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_add (by finiteness) hpq, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness)] at ht
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one] at ht
  norm_num at ht
  rw [← ENNReal.ofReal_toReal he]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.add_one_le_exp ((hellingerSq P R).toReal - (hellingerSq P Q).toReal / 6)]

end NonparametricBayes
