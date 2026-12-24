/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixedMoments

/-! # Compactly supported mixing densities for a smooth target
GV (2017), Lemma 9.11, pp. 241–244. We make the tail assumption
following (9.10) explicit. The ambient space may be any finite
dimensional real inner-product space, with an orthonormal basis
specifying the mixed partials. Positive anchors suffice in (9.9).
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
open scoped ContDiff
namespace NonparametricBayes

theorem smooth_gaussian_approximation
    {I X : Type*} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (e : OrthonormalBasis I ℝ X) {p L : X → ℝ} {m : ℕ} {γ c : ℝ}
    (hg : γ ∈ Ioc (0:ℝ) 1) (hc : 0 < c)
    (hp : ContDiff ℝ m p) (hf : IsUnitDensity volume p) (hn : ∀ x, 0 ≤ p x)
    (hL : Measurable L) (hl : ∀ x, 0 ≤ L x)
    (hs : ∀ w : Fin m → I, ∀ x, 0 < p x → ∀ y,
      |mixedEntry e p w (x+y)-mixedEntry e p w x| ≤ L x*exp (c*‖y‖^2)*‖y‖^γ)
    (hi : Integrable (fun x => (L x/p x)^2) (profileLaw volume p))
    (hd : ∀ j : Fin m, ∀ w : Fin (j.val+1) → I, Integrable
      (fun x => (|mixedEntry e p w x|/p x)^(2*(m+γ)/(j.val+1:ℝ))) (profileLaw volume p))
    {a b C τ : ℝ} (hb : 0 < b) (ht : 0 < τ) (hC : 0 ≤ C)
    (hT : ∀ᵐ x ∂(volume : Measure X), a < ‖x‖ → p x ≤ C*exp (-b*‖x‖^τ)) :
    ∃ A : ℝ, 0 < A ∧ SupportedApproximation volume gaussianSmoother p
      (fun s => Metric.closedBall 0 (A*(-log s)^τ⁻¹)) (m+γ) :=
  (mixed_top_growth e hs).gaussian_tail
    (mixed_taylor_moments e hp hn (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hg.1) hL hl hi hd)
      hp hf hn hg hc hb ht hC hT

end NonparametricBayes
