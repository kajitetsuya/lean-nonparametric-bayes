/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalEntropyTest
public import NonparametricBayes.Contraction.Contraction

/-! # Posterior risk with weighted geometric layers
GV (2017), Theorem 8.11, pp. 200–202. The local entropy and prior costs
can vary independently from shell to shell. The bounds also apply to
non-product experiments and priors with non-unit finite mass.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {K : Kernel Θ X} [IsMarkovKernel K]
    {π : Measure Θ} [IsFiniteMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]

/-- The cost of countably many local tests with geometric budgets. A
separate bad event B can be used for all remaining alternatives. -/
theorem IsPosterior.risk_geometric_le (hR : IsPosterior π K R)
    {A B : Set Θ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {Z : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    (U : ℕ → Set Θ) (hU : ∀ i, MeasurableSet (U i))
    (hc : A ⊆ B ∪ ⋃ i, U i) {α β : ℕ → ℝ≥0∞}
    (h : ∀ i, Testable P K (U i) (α i) (β i))
    {r s L : ℝ≥0∞} (h₁ : ∀ i, α i ≤ r^(i+1))
    (h₂ : ∀ i, β i * π (U i) ≤ z * (L * s^(i+1))) :
    (∫⁻ x, R x A ∂P) ≤ r * (1-r)⁻¹ + P {x | Z x < z} +
      (z⁻¹ * π B + L * (s * (1-s)⁻¹)) := by
  apply (hR.risk_le_of_countable_cover hA hB hZ hl hz ht U hU hc h).trans
  rw [mul_add]
  refine add_le_add (add_le_add ?_ le_rfl) (add_le_add le_rfl ?_)
  · exact (tsum_le_tsum h₁).trans_eq (ENNReal.tsum_geometric_add_one r)
  apply (mul_le_mul' le_rfl (tsum_le_tsum h₂)).trans
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
    ← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul]

/-- The evidence loss for a witness of positive mass with equal first
and second log budgets. The reserve is half of the actual mass. -/
theorem evidence_half_mass_le [IsProbabilityMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {W : Set Θ} (hW : MeasurableSet W) (hw : 0 < π W)
    {t : ℝ} (ht : 0 < t)
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal t) :
    P {x | (∫⁻ θ, ratio P K x θ ∂π) < ENNReal.ofReal (Real.exp (-(t+t))) *
      ENNReal.ofReal ((π W).toReal / 2)} ≤ ENNReal.ofReal (2/t) := by
  let m := (π W).toReal
  have hp : 0 < m := ENNReal.toReal_pos hw.ne' (measure_ne_top _ _)
  have he : ENNReal.ofReal m = π W := ENNReal.ofReal_toReal (measure_ne_top _ _)
  let r := ENNReal.ofReal (m/2)
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hp)).ne'
  have hsum : r + r ≤ π W := by
    unfold r
    rw [← ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le, add_halves, he]
  have hu : (ENNReal.ofReal t / ENNReal.ofReal (t ^ (2 : ℝ)) * π W) / r =
      ENNReal.ofReal (2/t) := by
    unfold r
    rw [← he, Real.rpow_two, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  rw [← hu]
  apply (ENNReal.le_div_iff_mul_le (.inl hr) (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  apply (evidence_failure_mul_le P (measurable_ratio P K) hsum
    (ENNReal.ofReal (Real.exp (-(t+t))))).trans
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  obtain ⟨hf,h₁,h₂⟩ := hm θ hθ
  apply le_trans _
      ((measure_setOf_lt_le_centeredLogMoment hf h₁ ht (by norm_num : (0 : ℝ) < 2)).trans
    (ENNReal.div_le_div_right h₂ _))
  apply measure_mono_ae
  filter_upwards [ratio_ae P K θ] with x hx using fun h => lt_of_eq_of_lt hx.symm h

end NonparametricBayes
