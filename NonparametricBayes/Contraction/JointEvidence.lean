/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.KLEvidence
public import NonparametricBayes.Contraction.FullEvidence

/-! # Exact non-strict evidence bounds at a positive witness
GV (2017), Lemma 8.21, p. 208. The lower-tail event includes equality.
A positive mass assumption is therefore retained even if a likelihood
can vanish under the external truth.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {W : Set Θ}

theorem evidence_joint_kl_le (hW : MeasurableSet W) (hw : π W ≠ 0)
    {t D : ℝ} (ht : 1 ≤ t) (hd : 0 < 1+D)
    (hm : ∀ θ ∈ W, FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ t) :
    P {x | (∫⁻ θ, ratio P K x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-((1+D)*t))) * π W} ≤
      ENNReal.ofReal (2/(1+D)) := by
  have hp := mul_pos hd (zero_lt_one.trans_le ht)
  apply (evidence_full_kl_le (measurable_ratio _ _) hW hw (fun θ _ => ratio_ae _ _ θ) hp hm).trans
  rw [← ENNReal.ofReal_div_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ hp hd]
  nlinarith

/-- In the notation of the book use t = n ε². -/
theorem evidence_joint_moment_le (hW : MeasurableSet W) (hw : π W ≠ 0)
    {t D k : ℝ} (ht : 0 < t) (hd : 0 < D) (hk : 1 ≤ k)
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) k hf ≤ ENNReal.ofReal ((Real.sqrt t)^k)) :
    P {x | (∫⁻ θ, ratio P K x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-((1+D)*t))) * π W} ≤
      ENNReal.ofReal ((D * Real.sqrt t)^(-k)) := by
  rw [show (1+D)*t = t+D*t by ring]
  apply (evidence_full_moment_le (measurable_ratio _ _) hW hw
    (fun θ _ => ratio_ae _ _ θ) (mul_pos hd ht) hk hm).trans_eq
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (mul_pos hd ht) k),
    ← Real.div_rpow (Real.sqrt_nonneg _) (mul_pos hd ht).le, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  have hs := Real.sq_sqrt ht.le
  congr 2
  field_simp
  exact hs

end NonparametricBayes
