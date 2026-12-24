/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalTesting
public import NonparametricBayes.Hellinger.HellingerBasic

/-! # Tests for the root mean square of coordinate Hellinger distances
GV (2017), Proposition D.9, pp. 540–541. The loss is an average
across coordinates, distinct from the Hellinger distance of the
product measures. The number of coordinates can be arbitrary and finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι Θ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q M : ∀ i, Measure (X i)}

/-- The root mean square of the coordinate Hellinger distances. -/
def averageHellinger (P Q : ∀ i, Measure (X i)) : ℝ :=
  √((∑ i, (hellingerSq (P i) (Q i)).toReal) / Fintype.card ι)

theorem card_mul_averageHellinger_sq (P Q : ∀ i, Measure (X i)) :
    Fintype.card ι * averageHellinger P Q ^ 2 =
      ∑ i, (hellingerSq (P i) (Q i)).toReal := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    rw [averageHellinger,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hn]

theorem averageHellinger_symm (P Q : ∀ i, Measure (X i)) :
    averageHellinger P Q = averageHellinger Q P := by
  unfold averageHellinger
  simp_rw [hellingerSq_symm (P _) (Q _)]

/-- A free tradeoff between the squared testing radius and the exponent. -/
theorem testable_average_budget [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] [∀ i, SigmaFinite (M i)]
    (hp : ∀ i, P i ≪ M i) (hq : ∀ i, Q i ≪ M i)
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    (hK : ∀ θ ∈ A, K θ = Measure.pi (q θ))
    (hdom : ∀ θ ∈ A, ∀ i, q θ i ≪ M i)
    {v r : ℝ} (hsep : v + r^2 ≤ averageHellinger P Q ^ 2 / 6)
    (hball : ∀ θ ∈ A, averageHellinger (q θ) Q ≤ r)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    Testable (Measure.pi P) K A (c * ENNReal.ofReal (exp (-(Fintype.card ι*v))))
      (c⁻¹ * ENNReal.ofReal (exp (-(Fintype.card ι*v)))) := by
  have h₁ : Fintype.card ι*v ≤ (∑ i, (hellingerSq (P i) (Q i)).toReal) / 6 := by
    rw [← card_mul_averageHellinger_sq]
    linarith [mul_le_mul_of_nonneg_left (show v ≤ averageHellinger P Q ^ 2/6 by
      linarith [sq_nonneg r]) (Nat.cast_nonneg (Fintype.card ι))]
  have h₂ (θ) (hθ : θ ∈ A) : Fintype.card ι*v + ∑ i, (hellingerSq (Q i) (q θ i)).toReal ≤
      (∑ i, (hellingerSq (Q i) (P i)).toReal) / 6 := by
    rw [← card_mul_averageHellinger_sq,← card_mul_averageHellinger_sq,
      averageHellinger_symm Q P,averageHellinger_symm Q (q θ)]
    have he := pow_le_pow_left₀ (show 0 ≤ averageHellinger (q θ) Q from Real.sqrt_nonneg _)
      (hball θ hθ) 2
    linarith [mul_le_mul_of_nonneg_left ((add_le_add_right he v).trans hsep)
      (Nat.cast_nonneg (Fintype.card ι))]
  simpa only [inv_inv] using testable_product_ball hp hq q hK hdom h₁ h₂
    (c := c⁻¹) (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc)

theorem testable_averageHellinger_ball [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] [∀ i, SigmaFinite (M i)]
    (hp : ∀ i, P i ≪ M i) (hq : ∀ i, Q i ≪ M i)
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    (hK : ∀ θ ∈ A, K θ = Measure.pi (q θ))
    (hdom : ∀ θ ∈ A, ∀ i, q θ i ≪ M i)
    {ε : ℝ} (he : 0 < ε) (hsep : ε ≤ averageHellinger P Q)
    (hball : ∀ θ ∈ A, averageHellinger (q θ) Q ≤ ε/5)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    Testable (Measure.pi P) K A (c * ENNReal.ofReal (exp (-(Fintype.card ι*ε^2)/8)))
      (c⁻¹ * ENNReal.ofReal (exp (-(Fintype.card ι*ε^2)/8))) := by
  have hv : ε^2/8 + (ε/5)^2 ≤ averageHellinger P Q ^ 2 / 6 := by
    nlinarith [pow_le_pow_left₀ he.le hsep 2]
  rw [show -(Fintype.card ι*ε^2)/8 = -(Fintype.card ι*(ε^2/8)) by ring]
  exact testable_average_budget hp hq q hK hdom hv hball hc hct

end NonparametricBayes
