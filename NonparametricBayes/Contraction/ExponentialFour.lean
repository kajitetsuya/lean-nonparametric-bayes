/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.FullExponential
public import NonparametricBayes.Testing.IID

/-! # Full-mass exponential evidence from Kaji's power-tail comparison
Based on Kaji (2026), Theorem 1, and GV (2017), Problems 8.6 and 8.8, p. 230.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem absolutelyContinuous_and_lintegral_le {δ M r : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hm : 0 ≤ M)
    (hh : hellingerSq P Q ≤ ENNReal.ofReal (r^2))
    (ht : tailPower P Q 4 δ ≤ ENNReal.ofReal M * hellingerSq P Q) :
    P ≪ Q ∧ (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P Q x)) ∂P) ≤
      ENNReal.ofReal (Real.exp ((12*δ + 2*M)*r^2)) := by
  have hp : tailPower P Q 4 δ ≤ ENNReal.ofReal (M*r^2) := by
    rw [ENNReal.ofReal_mul hm]
    exact ht.trans (mul_le_mul' le_rfl hh)
  have he :=
      absolutelyContinuous_and_lintegral_le_of_power_tail (by norm_num : (1:ℝ) < 4) hd hu
        (sq_nonneg r)
    (mul_nonneg hm (sq_nonneg r)) hh hp
  have hs : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hx : δ * (klUpperCoeff 4 * r^2 + δ⁻¹ * (M*r^2)) +
      (bernsteinUpperCoeff 4 δ * r^2 + 2*(M*r^2))/2 = (12*δ + 2*M)*r^2 := by
    rw [klUpperCoeff, bernsteinUpperCoeff, hs]
    field_simp
    ring
  rwa [hx] at he

/-- The coefficient in front of the failure probability is one. -/
theorem evidence_power_tail_four_le {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} (hW : MeasurableSet W) (hw : π W ≠ 0)
    (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {δ M r : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hm : 0 ≤ M)
    (hh : ∀ θ ∈ W, hellingerSq P (q θ) ≤ ENNReal.ofReal (r^2))
    (ht : ∀ θ ∈ W, tailPower P (q θ) 4 δ ≤ ENNReal.ofReal M * hellingerSq P (q θ))
    (s : ℝ) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-((12 + 2*M/δ + s)*n*r^2))) * π W} ≤
      ENNReal.ofReal (Real.exp (-δ*s*n*r^2)) := by
  have h := evidence_full_exp_product_le (P := fun _ : Fin n => P) (K := K)
    (fun θ _ => q θ) hW hw hK hd (z := fun _ => (12*δ+2*M)*r^2)
    (fun θ hθ _ => absolutelyContinuous_and_lintegral_le hd hu hm (hh θ hθ) (ht θ hθ))
    ((12+2*M/δ+s)*n*r^2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (n:ℝ)*((12*δ+2*M)*r^2)-δ*((12+2*M/δ+s)*n*r^2) = -δ*s*n*r^2 by
      field_simp; ring] at h
  exact h

end NonparametricBayes
