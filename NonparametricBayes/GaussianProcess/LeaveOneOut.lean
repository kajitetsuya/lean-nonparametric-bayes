/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.PredictionMoments

/-! # Leave-one-out prediction risk under a working Gaussian kernel
Rosa, arXiv:2512.20503v1, Theorem 1. For each omitted index the predictive law is for
the latent regression value, with the observation noise removed.
The other responses may come from a different model.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : I → Ω → ℝ} {v : I → ℝ} {V : ℝ}

def forecast (M : Matrix I I ℝ) (g : I → ℝ) (V : ℝ) (i : I)
    (ξ : I → Ω → ℝ) (x : Ω) :=
  gaussianReal (∑ j, deletedWeight M i j * (g j+ξ j x)) (deletedVariance M V i).toNNReal

theorem lintegral_forecast_eq_ofReal_deletedRisk (hm : M.PosSemidef) (hv : 0 ≤ V) (g : I → ℝ)
    (hi : ∀ j, Integrable (ξ j) P) (h : ∀ j, (∫ x, ξ j x ∂P) = 0)
    (hj : ∀ j k, Integrable (fun x => ξ j x*ξ k x) P)
    (hc : ∀ j k, (∫ x, ξ j x*ξ k x ∂P) = if j = k then v j else 0) (i : I) :
    (∫⁻ x, ∫⁻ z, ENNReal.ofReal ((z-g i)^2) ∂forecast M g V i ξ x ∂P) =
      ENNReal.ofReal (deletedRisk M g v V i) := by
  have he (x) : (∑ j, deletedWeight M i j * (g j+ξ j x)) =
      g i-deletedError M g i+scoreNoise ξ (deletedWeight M i) x := by
    simp only [deletedError,scoreNoise,mul_add,Finset.sum_add_distrib,sub_sub_cancel]
  have h₁ := score_first hi h (deletedWeight M i)
  have h₂ := score_second hj hc (deletedWeight M i)
  simp_rw [forecast,he]
  rw [averaged_square_eq h₁.1 h₂.1 h₁.2,h₂.2,Real.coe_toNNReal _ (deletedVariance_nonneg hm hv i)]
  rfl

theorem deletedRisk_nonneg (hm : M.PosSemidef) (hv : 0 ≤ V) (g : I → ℝ)
    (hw : ∀ j, 0 ≤ v j) (i : I) : 0 ≤ deletedRisk M g v V i :=
  add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (hw j))) (deletedVariance_nonneg hm hv i)

theorem forecast_oracle_le {A : Matrix I I ℝ} {b B C : ℝ}
    (hm : M.PosSemidef) (hv : 0 ≤ V) (hc : 0 ≤ C) (hC : ∀ i, 1+M i i ≤ C)
    {J : Type*} [Fintype J] (u : J → I → ℝ)
    (ha : A.PosSemidef) (he : M = (∑ j, outerRow (u j)) + A)
    (g : I → ℝ) {h : I → ℝ} (hb : 0 ≤ b) (hh : (b • M-outerRow h).PosSemidef)
    {d : I → ℝ} (hw : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (hB : 0 ≤ B) (hl : ∀ i, v i ≤ B+d i)
    (hi : ∀ j, Integrable (ξ j) P) (hmn : ∀ j, (∫ x, ξ j x ∂P) = 0)
    (hj : ∀ j k, Integrable (fun x => ξ j x*ξ k x) P)
    (hcov : ∀ j k, (∫ x, ξ j x*ξ k x ∂P) = if j = k then v j else 0) :
    (∑ i, ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((z-g i)^2) ∂forecast M g V i ξ x ∂P) ≤
      ENNReal.ofReal (oracle C V B ((g-h) ⬝ᵥ (g-h)+b) (Fintype.card J) (trace A) (∑ i, d i)) := by
  simp_rw [lintegral_forecast_eq_ofReal_deletedRisk hm hv g hi hmn hj hcov]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => deletedRisk_nonneg hm hv g hw i)]
  exact ENNReal.ofReal_le_ofReal (sum_le_oracle hm hv hc hC u ha he g hb hh hw hd hB hl)

end NonparametricBayes.RidgeRegression
