/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.MixedGaussianRates

/-! # Approximating Gaussian priors by their covariance kernels
GV (2017), pp. 345–348. Joint control of the covariance
entries on a norming family implies comparison of the full
dual standard deviations. This provides another route to a
common sieve that does not require monotone spectral densities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace NonparametricBayes

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν]

theorem covariance_direction_comm (hc : (∫ x, x ∂μ) = 0) (L M : StrongDual ℝ E) :
    M (covDirection μ L) = L (covDirection μ M) := by
  rw [covDirection_apply hc,covDirection_apply hc,covarianceBilinDual_comm]

theorem abs_sq_dualSize_le_sq_norm (hμ : (∫ x, x ∂μ) = 0) (hν : (∫ x, x ∂ν) = 0)
    (e : I → StrongDual ℝ E)
    (hn : ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ i, |e i x| ≤ r) → ‖x‖ ≤ r)
    {d : ℝ} (hd : 0 ≤ d)
    (hk : ∀ i j, |covarianceBilinDual μ (e i) (e j) -
      covarianceBilinDual ν (e i) (e j)| ≤ d)
    (L : StrongDual ℝ E) :
    |dualSize μ L ^ 2 - dualSize ν L ^ 2| ≤ d*‖L‖^2 := by
  have he (i) : ‖covDirection μ (e i) - covDirection ν (e i)‖ ≤ d := by
    refine hn _ _ hd fun j => ?_
    rw [map_sub,covDirection_apply hμ,covDirection_apply hν]
    exact hk i j
  have hl : ‖covDirection μ L - covDirection ν L‖ ≤ ‖L‖*d := by
    refine hn _ _ (by positivity) fun i => ?_
    rw [map_sub,covariance_direction_comm hμ,covariance_direction_comm hν,← map_sub,
      ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _))
  rw [dualSize_sq,dualSize_sq,← covDirection_apply hμ,← covDirection_apply hν,
    ← map_sub,← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_eq (by ring))

theorem kernel_modulus_standard_le (hμ : (∫ x, x ∂μ) = 0) (hν : (∫ x, x ∂ν) = 0)
    (e : I → StrongDual ℝ E)
    (hn : ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ i, |e i x| ≤ r) → ‖x‖ ≤ r)
    {d : ℝ} (hd : 0 ≤ d)
    (hk : ∀ i j, |covarianceBilinDual μ (e i) (e j) -
      covarianceBilinDual ν (e i) (e j)| ≤ d)
    (L : StrongDual ℝ E) :
    dualSize μ L ≤ dualSize ν L + √d*‖L‖ := by
  have hh := (abs_le.mp (abs_sq_dualSize_le_sq_norm hμ hν e hn hd hk L)).2
  have hv := dualSize_nonneg ν L
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,sq_sqrt hd]
  linarith [show 0 ≤ 2*dualSize ν L*(√d*‖L‖) by positivity]

theorem exists_dualSize_le_dualSize {A J : Type*} [MeasurableSpace A]
    (K : Kernel A E) (G : Set A) (ρ : J → Measure E) [∀ i, IsGaussian (ρ i)]
    (hμ : ∀ a ∈ G, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0)
    (hν : ∀ i, (∫ x, x ∂ρ i) = 0)
    (e : I → StrongDual ℝ E)
    (hn : ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ i, |e i x| ≤ r) → ‖x‖ ≤ r)
    {M r : ℝ} (hm : 0 < M) (hr : 0 < r)
    (h : ∀ a ∈ G, ∃ j, ∀ i k, |covarianceBilinDual (K a) (e i) (e k) -
      covarianceBilinDual (ρ j) (e i) (e k)| ≤ (r/M)^2) :
    ∀ a ∈ G, ∃ j, ∀ L : StrongDual ℝ E,
      M*dualSize (K a) L ≤ M*dualSize (ρ j) L + r*‖L‖ := by
  intro a ha
  obtain ⟨i,hi⟩ := h a ha
  obtain ⟨hg,hc⟩ := hμ a ha
  refine ⟨i,fun L => ?_⟩
  have hh := kernel_modulus_standard_le hc (hν i) e hn (sq_nonneg _) hi L
  rw [sqrt_sq (by positivity)] at hh
  refine (mul_le_mul_of_nonneg_left hh hm.le).trans_eq ?_
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hm.ne']

end NonparametricBayes
