/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianProjection

/-! # Normal tests from deterministic projection gaps
GV (2017), Lemma 8.27(i) and Theorem 8.26, p. 212. The second
test uses separation of the alternative itself, even if the center
of its covering ball is closer to the null.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {ι Θ : Type*} [Fintype ι]

/-- The sum of squared differences of two regression vectors. -/
def designSum (m q : ι → ℝ) := ∑ i, (q i-m i)^2

theorem two_mul_projection_eq_designSum (m a q : ι → ℝ) :
    2*(projection (a-m) q - projection (a-m) m) =
      designSum m a + designSum m q - designSum a q := by
  unfold projection designSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem projectionVariance_const (m a : ι → ℝ) (v : ℝ≥0) :
    projectionVariance (a-m) (fun _ => v) = (v:ℝ)*designSum m a := by
  simp [projectionVariance,designSum,Finset.mul_sum]

/-- A threshold with deviation B from the null mean and at least B
from every alternative. Exponents may depend on the center. -/
theorem testable_normal_gap_test (m a : ι → ℝ) {v : ℝ≥0} (q : Θ → ι → ℝ)
    {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hK : ∀ θ ∈ A, K θ = normalProduct (q θ) (fun _ => v))
    {B t u : ℝ} (ht : 0 < t)
    (h : ∀ θ ∈ A, 4*B ≤ designSum m a + designSum m (q θ) - designSum a (q θ))
    (he : u ≤ t*B - t^2/2*(v*designSum m a)) :
    Testable (normalProduct m (fun _ => v)) K A
      (ENNReal.ofReal (exp (-u))) (ENNReal.ofReal (exp (-u))) := by
  refine testable_projection_test m (a-m) _ q (fun _ _ => v) hK ht (projection (a-m) m + B) ?_ ?_
  · rw [projectionVariance_const]
    linarith
  intro θ hθ
  rw [projectionVariance_const]
  have hh := h θ hθ
  rw [← two_mul_projection_eq_designSum] at hh
  linarith [mul_le_mul_of_nonneg_left hh ht.le]

/-- Lemma 8.27(i) in squared Euclidean units. -/
theorem testable_normal_half_ball_test (m a : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Θ → ι → ℝ) {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hK : ∀ θ ∈ A, K θ = normalProduct (q θ) (fun _ => v))
    (h : ∀ θ ∈ A, designSum a (q θ) ≤ designSum m a / 4) :
    Testable (normalProduct m (fun _ => v)) K A
      (ENNReal.ofReal (exp (-(designSum m a / (32*v)))))
      (ENNReal.ofReal (exp (-(designSum m a / (32*v))))) := by
  have hp : 0 < (v:ℝ) := by positivity
  refine testable_normal_gap_test m a q hK (B := designSum m a/4)
    (by positivity : 0 < 1/(4*(v:ℝ))) ?_ ?_
  · intro θ hθ
    have hd : designSum m a ≤ 2 * (designSum m (q θ) + designSum a (q θ)) := by
      unfold designSum
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (2*q θ i - m i - a i)]
    linarith [h θ hθ]
  · field_simp
    linarith

/-- A cover center need not be a member of the separated band.
The error exponent is D/(12v) in unscaled squared distance. -/
theorem testable_normal_band_test (m a : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Θ → ι → ℝ) {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hK : ∀ θ ∈ A, K θ = normalProduct (q θ) (fun _ => v)) {D : ℝ}
    (h : ∀ θ ∈ A, D ≤ designSum m (q θ) ∧ designSum a (q θ) ≤ D/3) :
    Testable (normalProduct m (fun _ => v)) K A
      (ENNReal.ofReal (exp (-(D/(12*v))))) (ENNReal.ofReal (exp (-(D/(12*v))))) := by
  have hp : 0 < (v:ℝ) := by positivity
  refine testable_normal_gap_test m a q hK (B := designSum m a/4 + D/6)
    (by positivity : 0 < 1/(2*(v:ℝ))) ?_ ?_
  · intro θ hθ
    linarith [(h θ hθ).1,(h θ hθ).2]
  · field_simp
    linarith

end NonparametricBayes
