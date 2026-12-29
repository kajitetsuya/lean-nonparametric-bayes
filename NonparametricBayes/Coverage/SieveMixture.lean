/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MixtureBall
public import NonparametricBayes.Posterior.Bayes

/-! # Exact posterior averaging with a shared likelihood
Rousseau and Szabó, arXiv:1609.05067v4, Equation (4), PDF p. 4 and Section 2.1, p. 11. Labels may overlap in the ambient parameter space. One can use tagged parameters if the likelihood itself depends on the model index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → ℝ≥0∞} {f : X → ℝ≥0∞}

def price (ρ : ℕ → Measure X) (w : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞) (i : ℕ) :=
  w i * ∫⁻ x, f x ∂ρ i

def modelWeights (ρ : ℕ → Measure X) (w : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞) (i : ℕ) :=
  price ρ w f i / ∫⁻ x, f x ∂mix w ρ

theorem mix_integral (ρ : ℕ → Measure X) (w : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂mix w ρ) = ∑' i, price ρ w f i := by
  rw [mix,lintegral_sum_measure]
  exact tsum_congr fun i => by rw [price,lintegral_smul_measure,smul_eq_mul]

theorem lintegral_le_lintegral_mix (ρ : ℕ → Measure X) (w : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞) (j : ℕ) :
    w j * (∫⁻ x, f x ∂ρ j) ≤ ∫⁻ x, f x ∂mix w ρ := by
  rw [mix_integral]
  exact le_tsum (f := price ρ w f) j

omit [∀ i, IsProbabilityMeasure (ρ i)] in
theorem modelWeights_sum (h : (∫⁻ x, f x ∂mix w ρ) ∈ Ioo (0:ℝ≥0∞) ∞) :
    ∑' i, modelWeights ρ w f i = 1 := by
  simp only [modelWeights,div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right,← mix_integral,ENNReal.mul_inv_cancel h.1.ne' h.2.ne]

omit [∀ i, IsProbabilityMeasure (ρ i)] in
theorem weightedUpdate_eq_mix
    (h : (∫⁻ x, f x ∂mix w ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (he : ∀ i, (∫⁻ x, f x ∂ρ i) < ∞) (F : Measure X) :
    weightedUpdate (mix w ρ) f F = mix (modelWeights ρ w f) (fun i => weightedUpdate (ρ i) f (ρ i)) := by
  ext A hA
  rw [weightedUpdate_apply h hA]
  have hx : (∫⁻ x in A, f x ∂mix w ρ) = ∑' i, w i * ∫⁻ x in A, f x ∂ρ i := by
    rw [← lintegral_indicator hA,mix_integral]
    exact tsum_congr fun i => by rw [price,lintegral_indicator hA]
  rw [hx,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  unfold mix
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  simp only [smul_apply,smul_eq_mul,modelWeights,price,div_eq_mul_inv,mix]
  rw [← evidence_mul_update_eq (F := ρ i) hA (he i)]
  ac_rfl

end NonparametricBayes.SieveCoverage
