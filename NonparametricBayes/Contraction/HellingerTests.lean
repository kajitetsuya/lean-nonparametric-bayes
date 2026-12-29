/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Products
public import NonparametricBayes.Testing.LocalTesting

/-!
# From Hellinger covers and coordinate tails to finite posterior risk

GV (2017), Theorems 8.9 and 8.23, pp. 197 and 209, and the testing principle
of Appendix D. Centers can be external to the parameter family. Only the part
of the sieve intersecting the alternative needs to be covered.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

/-- A symmetry lemma under a shared reference, including zeros. -/
theorem hellingerSq_swap_of_ac {X : Type*} [MeasurableSpace X]
    {P Q M : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite M]
    (hp : P ≪ M) (hq : Q ≪ M) : hellingerSq P Q = hellingerSq Q P := by
  rw [hellingerSq_reference hp hq, hellingerSq_reference hq hp]
  exact lintegral_congr fun x => congrArg ENNReal.ofReal (sub_sq_comm _ _)

/-- A finite Hellinger cover of a possibly infinite family produces local tests.
The admissible squared radius at each center is its squared separation divided
by six minus the required exponent. All distances are sums over coordinates. -/
theorem hasTestCover_of_hellinger {ι Θ : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (M i)]
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    (hK : ∀ θ ∈ A, K θ = Measure.pi (q θ))
    (hp : ∀ i, P i ≪ M i) (hq : ∀ θ ∈ A, ∀ i, q θ i ≪ M i)
    {N : ℕ} (center : Fin N → ∀ i, Measure (X i))
    [∀ j i, IsProbabilityMeasure (center j i)] (hc : ∀ j i, center j i ≪ M i)
    {H E : ℝ} (hn : (N:ℝ) ≤ Real.exp H)
    (hsep : ∀ j, E ≤ (∑ i, (hellingerSq (P i) (center j i)).toReal) / 6)
    (hcov : ∀ θ ∈ A, ∃ j, E + ∑ i, (hellingerSq (center j i) (q θ i)).toReal ≤
      (∑ i, (hellingerSq (P i) (center j i)).toReal) / 6) :
    HasTestCover (Measure.pi P) K A H E := by
  let U : Fin N → Set Θ := fun j => {θ |
    E + ∑ i, (hellingerSq (center j i) (q θ i)).toReal ≤
    (∑ i, (hellingerSq (P i) (center j i)).toReal) / 6}
  refine ⟨N, U, hn, hcov, fun j => ?_⟩
  have he : (∑ i, (hellingerSq (center j i) (P i)).toReal) =
      ∑ i, (hellingerSq (P i) (center j i)).toReal := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hellingerSq_swap_of_ac (hc j i) (hp i)]
  have ht := testable_product_ball hp (hc j) (K := K) (A := A ∩ U j) q
    (fun θ hθ => hK θ hθ.1) (fun θ hθ => hq θ hθ.1) (hsep j)
    (fun θ hθ => by rw [he]; exact hθ.2) (c := 1) one_ne_zero ENNReal.one_ne_top
  simpa only [inv_one, one_mul] using ht

/-- End-to-end finite risk bound from geometric and prior-mass inputs.
Both the local tests and the joint likelihood moments are derived here.
No product law is needed off the witness and the tested portion of the sieve.
Compare GV (2017), pp. 197 and 209 and Kaji (2026), Theorem 2. -/
theorem IsPosterior.risk_le_of_hellinger_cover {ι Θ : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (∀ i, X i)]
    {P M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (M i)]
    {π : Measure Θ} [IsProbabilityMeasure π] {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]
    {R : Kernel (∀ i, X i) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    (hK : ∀ θ ∈ W ∪ (A ∩ S), K θ = Measure.pi (q θ))
    {t L b : ℝ} (ht : 0 < t) (hm : ENNReal.ofReal (Real.exp (-L)) ≤ π W)
    {c : ι → ℝ} {r a u v : ι → ℝ≥0∞} (hc : ∀ i, 1 < c i)
    (hh : ∀ θ ∈ W, ∀ i, hellingerSq (P i) (q θ i) ≤ r i)
    (htail : ∀ θ ∈ W, ∀ i, tailLogMoment (P i) (q θ i) (c i) 2 ≤ a i)
    (hu : ∀ i, ENNReal.ofReal (klUpperCoeff (c i)) * r i +
      ENNReal.ofReal (Real.log (c i))⁻¹ * a i < u i)
    (hv : ∀ i, ENNReal.ofReal (variationUpperCoeff (c i) 2) * r i + a i < v i)
    (hsu : ∑ i, u i ≤ ENNReal.ofReal t) (hsv : ∑ i, v i ≤ ENNReal.ofReal t)
    (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-(L+t+t+b))))
    (hp : ∀ i, P i ≪ M i) (hq : ∀ θ ∈ A ∩ S, ∀ i, q θ i ≪ M i)
    {N : ℕ} (center : Fin N → ∀ i, Measure (X i))
    [∀ j i, IsProbabilityMeasure (center j i)] (hcenter : ∀ j i, center j i ≪ M i)
    {H E : ℝ} (hn : (N:ℝ) ≤ Real.exp H) (hsize : H + b ≤ E) (hmiss : L+t+t+b ≤ E)
    (hsep : ∀ j, E ≤ (∑ i, (hellingerSq (P i) (center j i)).toReal) / 6)
    (hcov : ∀ θ ∈ A ∩ S, ∃ j, E + ∑ i, (hellingerSq (center j i) (q θ i)).toReal ≤
      (∑ i, (hellingerSq (P i) (center j i)).toReal) / 6) :
    (∫⁻ x, R x A ∂Measure.pi P) ≤ ENNReal.ofReal (Real.exp (-b)) +
      ENNReal.ofReal (2/t) + ENNReal.ofReal (4 * Real.exp (-b)) := by
  have hcover := hasTestCover_of_hellinger (K := K) (A := A ∩ S) q
    (fun θ hθ => hK θ (.inr hθ)) hp hq center hcenter hn hsep hcov
  exact hR.risk_le_of_product_tails q hA hW (fun θ hθ => hK θ (.inl hθ))
    ht hm hc hh htail hu hv hsu hsv hs (hcover.testable hsize hmiss)

end NonparametricBayes
