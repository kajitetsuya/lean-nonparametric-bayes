/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.AverageHellinger

/-! # An asymmetric test for the independent-observation theorem
GV (2017), Theorem 8.23, p. 209, (8.26)–(8.27). At the radius
one sixth of the separation, choose a threshold that spends 1/8
of the exponent on the alternative side. This permits prior growth
at exponent 1/4, beyond the symmetric testing exponent.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

theorem testable_shifted_product_test {ι Θ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q M : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    [∀ i, SigmaFinite (M i)] (hp : ∀ i, P i ≪ M i) (hq : ∀ i, Q i ≪ M i)
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    (hK : ∀ θ ∈ A, K θ = Measure.pi (q θ))
    (hdom : ∀ θ ∈ A, ∀ i, q θ i ≪ M i)
    {s : ℝ} (hs : 0 < s) (hsep : s ≤ averageHellinger P Q)
    (hball : ∀ θ ∈ A, averageHellinger (q θ) Q ≤ s/6) :
    Testable (Measure.pi P) K A
      (ENNReal.ofReal (exp (-(Fintype.card ι*s^2/72))))
      (ENNReal.ofReal (exp (-(19*Fintype.card ι*s^2/72)))) := by
  have hv : 5*s^2/36 + (s/6)^2 ≤ averageHellinger P Q ^ 2/6 := by
    linarith [pow_le_pow_left₀ hs.le hsep 2]
  let c := (Fintype.card ι:ℝ)*s^2/8
  have ht := testable_average_budget hp hq q hK hdom hv hball
    (c := ENNReal.ofReal (exp c)) (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _),← exp_neg,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add,
    show c + -(Fintype.card ι * (5*s^2/36)) = -(Fintype.card ι*s^2/72) by unfold c;ring,
    show -c + -(Fintype.card ι * (5*s^2/36)) = -(19*Fintype.card ι*s^2/72) by unfold c;ring] at ht
  exact ht

end NonparametricBayes
