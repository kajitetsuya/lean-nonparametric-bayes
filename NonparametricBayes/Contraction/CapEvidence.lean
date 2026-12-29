/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.QuarterMoment
public import NonparametricBayes.Contraction.ExponentialFour

/-! # Evidence under an essential likelihood bound
GV (2017), Problem 8.6, (8.58), p. 230. Witness mass must be positive
for the non-strict failure event. The exponent constant is one eighth.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

/-- The bound holds on every measurable positive-mass subset of the
cap-weighted Hellinger region. Off this subset the model is unrestricted. -/
theorem evidence_of_bounded_ratio {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} (hW : MeasurableSet W) (hw : π W ≠ 0)
    (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n) {ε : ℝ}
    (hh : ∀ θ ∈ W, likelihoodCap P (q θ) * hellingerSq P (q θ) ≤ ENNReal.ofReal (ε^2)) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-(3*n*ε^2))) * π W} ≤
      ENNReal.ofReal (Real.exp (-((1/8)*n*ε^2))) := by
  have h := evidence_full_exp_product_le (P := fun _ : Fin n => P) (K := K)
    (fun θ _ => q θ) hW hw hK (by norm_num : (0:ℝ)<1/4) (z := fun _ => (5/8)*ε^2)
    (fun θ hθ _ => absolutelyContinuous_and_lintegral_le_ofReal_exp (sq_nonneg ε) (hh θ hθ))
      (3*n*ε^2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (n:ℝ)*((5/8)*ε^2) - (1/4)*(3*n*ε^2) = -((1/8)*n*ε^2) by ring] at h
  exact h

end NonparametricBayes
