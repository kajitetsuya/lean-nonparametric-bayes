/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Hellinger.Centering
public import Mathlib.Analysis.MeanInequalities

/-! # Deterministic square-function comparisons
GV (2017), Lemma K.4, p. 610. Applies to any finite index type.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

theorem energy_sub_le (x y : I → ℝ) :
    (∑ i, (x i - y i)^2) ≤ 2 * ((∑ i, x i^2) + ∑ i, y i^2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]

theorem energy_sub_rpow_le {p : ℝ} (hp : 2 ≤ p) (x y : I → ℝ) :
    (∑ i, (x i - y i)^2)^(p/2) ≤ (2:ℝ)^p / 2 *
      ((∑ i, x i^2)^(p/2) + (∑ i, y i^2)^(p/2)) := by
  let a := ∑ i, x i^2
  let b := ∑ i, y i^2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := Hellinger.abs_sub_rpow_le_two_rpow_half_mul
    (by linarith : 1 ≤ p/2) a (-b)
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha, abs_neg,
    abs_of_nonneg hb] at hc
  refine (Real.rpow_le_rpow (by positivity) (energy_sub_le x y) (by linarith : 0 ≤ p/2)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (add_nonneg ha hb)]
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^(p/2))).trans_eq
  rw [← mul_assoc, ← mul_div_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_halves]

theorem energy_rpow_le {p : ℝ} (hp : 2 ≤ p) (x : I → ℝ) :
    (∑ i, x i ^ 2) ^ (p/2) ≤ (Fintype.card I : ℝ) ^ (p/2-1) * ∑ i, |x i|^p := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => x i ^ 2) (by linarith : 1 ≤ p/2) (fun i _ => sq_nonneg _)
  have he (i) : (x i ^ 2) ^ (p/2) = |x i|^p := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    push_cast
    ring_nf
  simpa only [Finset.card_univ, he] using h

end NonparametricBayes
