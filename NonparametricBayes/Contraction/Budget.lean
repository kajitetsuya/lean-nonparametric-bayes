/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Contraction

/-!
# Exponential budgets for posterior testing

GV (2017), Theorem 8.9, pp. 197–198. Separate the prior cost L, a common
information budget t, and the margin b remaining in the testing exponent.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

private theorem reserve_error {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    ((ENNReal.ofReal t / ENNReal.ofReal (t ^ (2 : ℝ))) * ENNReal.ofReal m) /
      ENNReal.ofReal (m / 2) = ENNReal.ofReal (2 / t) := by
  rw [Real.rpow_two, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

private theorem miss_error {t L b m : ℝ} (hm : Real.exp (-L) ≤ m) :
    (ENNReal.ofReal (Real.exp (-(t+t))) * ENNReal.ofReal (m / 2))⁻¹ *
      (ENNReal.ofReal (Real.exp (-(L+t+t+b))) + ENNReal.ofReal (Real.exp (-(L+t+t+b)))) ≤
      ENNReal.ofReal (4 * Real.exp (-b)) := by
  have hpos := (Real.exp_pos _).trans_le hm
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  have he : Real.exp (-(L+t+t+b)) = Real.exp (-b) * Real.exp (-(t+t)) * Real.exp (-L) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ Real.exp (-b) * Real.exp (-(t+t)) by positivity)]

/-- If KL and centered log variance are bounded by t on a witness of mass
at least exp(-L), a test and sieve with remaining exponent b cost at most
4 exp(-b) in posterior risk. No ordering between L, t, and b is assumed.
The factor two in the moment term is the price of the reserve proof. -/
theorem IsPosterior.risk_le_of_budgets {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K]
    {π : Measure Θ} [IsProbabilityMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {t L b : ℝ} (ht : 0 < t) (hm : ENNReal.ofReal (Real.exp (-L)) ≤ π W)
    (hw : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal t)
    {α : ℝ≥0∞} (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-(L+t+t+b))))
    (htest : Testable P K (A ∩ S) α (ENNReal.ofReal (Real.exp (-(L+t+t+b))))) :
    (∫⁻ x, R x A ∂P) ≤ α + ENNReal.ofReal (2/t) + ENNReal.ofReal (4 * Real.exp (-b)) := by
  let m := (π W).toReal
  have he : ENNReal.ofReal m = π W := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hm' : Real.exp (-L) ≤ m := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rwa [he]
  have hm0 := (Real.exp_pos _).trans_le hm'
  let r := ENNReal.ofReal (m / 2)
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hm0)).ne'
  have hr' : r + r ≤ π W := by
    unfold r
    rw [← ENNReal.ofReal_add (half_pos hm0).le (half_pos hm0).le, add_halves, he]
  have h := hR.risk_le_of_test hA hW hr ENNReal.ofReal_ne_top hr ENNReal.ofReal_ne_top
    hr' ht (by norm_num : (0:ℝ) < 2) hw htest
  rw [← he, show r = ENNReal.ofReal (m/2) from rfl, reserve_error ht hm0] at h
  refine h.trans (add_le_add le_rfl (le_trans (mul_le_mul' le_rfl
    (add_le_add ?_ hs)) (miss_error hm')))
  exact (mul_le_mul' le_rfl (prob_le_one (μ := π) (s := A))).trans (mul_one _).le

end NonparametricBayes
