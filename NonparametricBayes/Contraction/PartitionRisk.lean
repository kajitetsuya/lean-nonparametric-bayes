/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.PartitionTest
public import NonparametricBayes.Contraction.FullEvidence
public import NonparametricBayes.Contraction.Experiment

/-! # Posterior risk from a countable complexity sum
GV (2017), Theorem 8.14, pp. 203–204. The evidence bound is paid once,
independently of how many sets cover the bad region.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {I Θ X : Type*} [Countable I] [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

omit [IsProbabilityMeasure P] in
theorem IsPosterior.risk_partition_le (hR : IsPosterior π K R)
    {A : Set Θ} (ha : MeasurableSet A)
    {Z : X → ℝ≥0∞} (hm : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (hz : z ≠ 0) (hz' : z ≠ ∞)
    (U : I → Set Θ) (hU : ∀ i, MeasurableSet (U i)) (hu : A ⊆ ⋃ i, U i)
    {N : I → ℝ≥0∞} (hn : ∀ i, π (U i) ≤ N i)
    {δ B : ℝ≥0∞} (ht : ∀ i, Testable P K (U i) (N i * δ^2) (δ^2))
    (hs : (∑' i, (N i * π (U i))^(1/2:ℝ)) ≤ B) :
    (∫⁻ x, R x A ∂P) ≤ B*δ + P {x | Z x < z} + z⁻¹ * (B*δ) := by
  obtain ⟨α,β,h,hsz,hmiss⟩ := exists_partition_budgets hn ht hs
  have hr := hR.risk_le_of_countable_cover ha MeasurableSet.empty hm hl hz hz' U hU
    (hu.trans subset_union_right) h
  rw [measure_empty,zero_add] at hr
  exact hr.trans (add_le_add (add_le_add hsz le_rfl) (mul_le_mul' le_rfl hmiss))

theorem IsPosterior.risk_partition_moment_le [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (hR : IsPosterior π K R) {A W : Set Θ} (ha : MeasurableSet A) (hw : MeasurableSet W)
    {t C : ℝ} (ht : 0 < t) (hc : 0 ≤ C) (hp : ENNReal.ofReal (Real.exp (-(C*t))) ≤ π W)
    (hinfo : ∀ θ ∈ W, ∃ h : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 h ≤ ENNReal.ofReal t)
    (U : I → Set Θ) (hU : ∀ i, MeasurableSet (U i)) (hu : A ⊆ ⋃ i, U i)
    {N : I → ℝ≥0∞} (hn : ∀ i, π (U i) ≤ N i)
    (htest : ∀ i, Testable P K (U i)
      (N i * ENNReal.ofReal (Real.exp (-(2*(C+4)*t)))) (ENNReal.ofReal (Real.exp (-(2*(C+4)*t)))))
    (hs : (∑' i, (N i * π (U i))^(1/2:ℝ)) ≤ ENNReal.ofReal (Real.exp t)) :
    (∫⁻ x, R x A ∂P) ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (1/t) +
      ENNReal.ofReal (Real.exp (-t)) := by
  let δ := ENNReal.ofReal (Real.exp (-((C+4)*t)))
  let z := ENNReal.ofReal (Real.exp (-(t+t))) * π W
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hp).ne'
  have hz' : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hd : δ^2 = ENNReal.ofReal (Real.exp (-(2*(C+4)*t))) := by
    unfold δ
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,sq,← Real.exp_add]
    congr 2
    ring
  have h0 := hR.risk_partition_le ha (measurable_ratio P K).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind _ _ _) hz hz' U hU hu hn (δ := δ) (by rw [hd]; exact htest)
      hs
  refine h0.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · unfold δ
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  · refine (measure_lintegral_lt_le_of_moment (measurable_ratio P K) hw (fun θ _ => ratio_ae P K θ)
      ht (by norm_num : (1:ℝ) ≤ 2) hinfo).trans_eq ?_
    rw [Real.rpow_two,← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
    congr 1
    field_simp
  have h1 : ENNReal.ofReal (Real.exp t) * δ ≤ z * ENNReal.ofReal (Real.exp (-t)) := by
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl)
    unfold δ
    repeat' rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel hz hz',one_mul]

end NonparametricBayes
