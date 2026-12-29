/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ForecastIdentity

/-! # A conditional risk budget for a leave-one-out design
Rosa, arXiv:2512.20503v1, Theorem 1. The input is the law of a prediction conditional
on all design points, averaged over the true response noise.
The comparator and feature decomposition may depend on the design.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {X F Ω : Type*} [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace Ω]
    {n : ℕ} {Q : Kernel (Fin n → X) F}
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem design_risk_le
    (x : Fin (n+1) → X) {q : X → F → ℝ} (hq : ∀ z, Measurable (q z))
    (g : X → ℝ) {M A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {V b C B : ℝ}
    (hm : M.PosSemidef) (hv : 0 ≤ V) (hc : 0 ≤ C) (hC : ∀ i, 1+M i i ≤ C)
    {J : Type*} [Fintype J] (u : J → Fin (n+1) → ℝ)
    (ha : A.PosSemidef) (he : M = (∑ j, outerRow (u j)) + A)
    {h : Fin (n+1) → ℝ} (hb : 0 ≤ b) (hh : (b • M-outerRow h).PosSemidef)
    {v d : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (hB : 0 ≤ B) (hl : ∀ i, v i ≤ B+d i)
    {ξ : Fin (n+1) → Ω → ℝ} (hξ : ∀ j, Measurable (ξ j))
    (hi : ∀ j, Integrable (ξ j) P) (hmn : ∀ j, (∫ y, ξ j y ∂P) = 0)
    (hj : ∀ j k, Integrable (fun y => ξ j y*ξ k y) P)
    (hcov : ∀ j k, (∫ y, ξ j y*ξ k y ∂P) = if j = k then v j else 0)
    (hQ : ∀ i : Fin (n+1), (Q (x ∘ i.succAbove)).map (q (x i)) =
      P.bind (forecast M (g ∘ x) V i ξ)) :
    (∑ i, testLoss Q (pointLoss q g) (split i x)) ≤
      ENNReal.ofReal (oracle C V B (((g ∘ x)-h) ⬝ᵥ ((g ∘ x)-h)+b)
        (Fintype.card J) (trace A) (∑ i, d i)) := by
  refine le_trans (b := ∑ i, ENNReal.ofReal (deletedRisk M (g ∘ x) v V i)) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => (lintegral_eq_ofReal_deletedRisk hm hv (g ∘ x)
      hξ hi hmn hj hcov i (hq (x i)) (hQ i)).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => deletedRisk_nonneg hm hv (g ∘ x) hw i)]
  exact ENNReal.ofReal_le_ofReal (sum_le_oracle hm hv hc hC u ha he (g ∘ x) hb hh hw hd hB hl)

end NonparametricBayes.RidgeRegression
