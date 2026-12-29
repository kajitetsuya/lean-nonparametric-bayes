/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleSeparation

/-! # Location and scale tests at fixed designs
GV (2017), Theorem 11.23, p. 323, and the projection argument
in Lemma 8.27, p. 212. A location gap can be tested by a single
projection even when the noise level varies among alternatives.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {ι Θ : Type*} [Fintype ι]

theorem testable_regression_projection_gap (m u : ι → ℝ) (q : Θ → ι → ℝ) (v : Θ → ℝ)
    {s b : ℝ} (hs : s^2 ≤ b^2) {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hk : ∀ θ ∈ A, K θ = fixedRegressionLaw (q θ) (v θ))
    (hv : ∀ θ ∈ A, (v θ)^2 ≤ b^2)
    {B t E : ℝ} (ht : 0 < t)
    (h : ∀ θ ∈ A, 4*B ≤ designSum m u + designSum m (q θ) - designSum u (q θ))
    (he : E ≤ t*B - t^2/2*(b^2*designSum m u)) :
    Testable (fixedRegressionLaw m s) K A (ENNReal.ofReal (exp (-E)))
      (ENNReal.ofReal (exp (-E))) := by
  have hd : 0 ≤ designSum m u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw (x : ℝ) (hx : x^2 ≤ b^2) :
      t^2/2*projectionVariance (u-m) (fun _ => fixedNoiseVariance x) ≤ t^2/2*(b^2*designSum m u) := by
    rw [projectionVariance_const]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hd) (by positivity)
  refine testable_projection_test m (u-m) (fun _ => fixedNoiseVariance s) q
    (fun θ _ => fixedNoiseVariance (v θ)) hk ht (projection (u-m) m + B) ?_ ?_
  · linarith [hw _ hs]
  intro θ hθ
  have hh := h θ hθ
  rw [← two_mul_projection_eq_designSum] at hh
  linarith [hw _ (hv θ hθ),mul_le_mul_of_nonneg_left hh ht.le]

theorem testable_regression_location_test (m u : ι → ℝ) (q : Θ → ι → ℝ) (v : Θ → ℝ)
    {s b T : ℝ} (hb : 0 < b) (hs : s^2 ≤ b^2)
    (hd : 1024*b^2*T ≤ designSum m u)
    {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hk : ∀ θ ∈ A, K θ = fixedRegressionLaw (q θ) (v θ))
    (hv : ∀ θ ∈ A, (v θ)^2 ≤ b^2)
    (hc : ∀ θ ∈ A, designSum u (q θ) ≤ b^2*T) :
    Testable (fixedRegressionLaw m s) K A (ENNReal.ofReal (exp (-(32*T))))
      (ENNReal.ofReal (exp (-(32*T)))) := by
  refine testable_regression_projection_gap m u q v hs hk hv (B := designSum m u/4)
    (show 0 < 1/(4*b^2) by positivity) ?_ ?_
  · intro θ hθ
    have hu : designSum m u ≤ 2*(designSum m (q θ)+designSum u (q θ)) := by
      unfold designSum
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2*q θ i - u i - m i)]
    have hn : 0 ≤ designSum u (q θ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hc θ hθ]
  field_simp
  linarith

/-- It suffices that either component of the center be separated.
Within the cell a single quadratic diameter controls both tests. -/
theorem testable_regression_cell_test (m u : ι → ℝ) (q : Θ → ι → ℝ) (v : Θ → ℝ)
    {s t a b T : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hT : 0 ≤ T) (hd : 1024*b^2*T ≤ designSum m u ∨
      1024*b^2*T ≤ Fintype.card ι*(s-t)^2)
    {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hk : ∀ θ ∈ A, K θ = fixedRegressionLaw (q θ) (v θ))
    (hv : ∀ θ ∈ A, v θ ∈ Icc a b)
    (hc : ∀ θ ∈ A, designSum u (q θ) + 4*Fintype.card ι*(t-v θ)^2 ≤ a^2*T) :
    Testable (fixedRegressionLaw m s) K A (ENNReal.ofReal (exp (-(32*T))))
      (ENNReal.ofReal (exp (-(32*T)))) := by
  rcases hd with hd|hd
  · refine testable_regression_location_test m u q v (ha.trans_le (hs.1.trans hs.2))
      (pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 _) hd hk
      (fun θ hθ => pow_le_pow_left₀ (ha.le.trans (hv θ hθ).1) (hv θ hθ).2 _) ?_
    intro θ hθ
    refine le_trans (le_trans (le_add_of_nonneg_right (by positivity)) (hc θ hθ)) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (hs.1.trans hs.2) _) hT
  exact testable_regression_scale_test m u q v ha (ha.trans_le hs.1) ht.1 hs.2 ht.2 hT hd hk
    (fun θ hθ => (hv θ hθ).1) hc

end NonparametricBayes
