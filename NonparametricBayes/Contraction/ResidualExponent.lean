/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.GoodEvidence
public import NonparametricBayes.Contraction.RemainingMass
public import NonparametricBayes.Contraction.MomentSummability

/-! # Sub-endpoint exponential rates for residual sets
GV (2017), Theorem 8.20, p. 207. A ratio of order exp(−2t)
gives a posterior threshold exp(−γt) at any fixed γ < 1. The bound
retains the two slack parameters separately.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem residual_exponential_le {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {A W : Set Θ} (hw : MeasurableSet W) (hp : π W ≠ 0)
    {t k a b γ : ℝ} (ht : 0 < t) (hk : 1 ≤ k) (ha : 0 < a)
    (hm : ∀ θ ∈ W, ∃ h : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) k h ≤ ENNReal.ofReal ((Real.sqrt t)^k))
    (hs : π A ≤ ENNReal.ofReal (Real.exp (-((1+a+γ+b)*t))) * π W) :
    P {x | ENNReal.ofReal (Real.exp (-(γ*t))) ≤ R x A} ≤
      ENNReal.ofReal ((a*Real.sqrt t)^(-k)) + ENNReal.ofReal (Real.exp (-(b*t))) := by
  let z := ENNReal.ofReal (Real.exp (-(t+a*t))) * π W
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp
  have hz' : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hA : π (toMeasurable π A) ≤
      z * (ENNReal.ofReal (Real.exp (-(γ*t))) * ENNReal.ofReal (Real.exp (-(b*t)))) := by
    rw [measure_toMeasurable]
    refine hs.trans_eq ?_
    unfold z
    rw [mul_right_comm _ (π W),← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← Real.exp_add]
    rw [show -(t+a*t)+(-(γ*t) + -(b*t)) = -((1+a+γ+b)*t) by ring]
  refine le_trans (measure_mono
    (t := {x | ENNReal.ofReal (Real.exp (-(γ*t))) ≤ R x (toMeasurable π A)})
    fun x hx => le_trans hx (measure_mono (subset_toMeasurable π A))) ?_
  refine (hR.tail_residual_le (measurableSet_toMeasurable π A)
    (measurable_ratio P K).lintegral_prod_right (withDensity_lintegral_ratio_le_bind P K π)
    hz hz' (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hA).trans ?_
  refine add_le_add ?_ le_rfl
  refine (measure_lintegral_lt_le_of_moment (measurable_ratio P K) hw (fun θ _ => ratio_ae _ _ θ)
    (mul_pos ha ht) hk hm).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (mul_pos ha ht) k),
    ← Real.div_rpow (Real.sqrt_nonneg _) (mul_pos ha ht).le,Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  have h : Real.sqrt t / (a*t) = (a*Real.sqrt t)⁻¹ := by
    have := Real.sqrt_pos.mpr ht
    field_simp
    exact Real.sq_sqrt ht.le
  rw [h]

theorem residual_two_le {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {A W : Set Θ} (hw : MeasurableSet W) (hp : π W ≠ 0)
    {t k γ : ℝ} (ht : 0 < t) (hk : 1 ≤ k) (hγ : γ < 1)
    (hm : ∀ θ ∈ W, ∃ h : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) k h ≤ ENNReal.ofReal ((Real.sqrt t)^k))
    (hs : π A ≤ ENNReal.ofReal (Real.exp (-(2*t))) * π W) :
    P {x | ENNReal.ofReal (Real.exp (-(γ*t))) ≤ R x A} ≤
      ENNReal.ofReal (((1-γ)/2*Real.sqrt t)^(-k)) +
        ENNReal.ofReal (Real.exp (-((1-γ)/2*t))) := by
  apply residual_exponential_le hR hw hp ht hk (by linarith) hm
  rwa [show 1+(1-γ)/2+γ+(1-γ)/2=2 by ring]

end NonparametricBayes
