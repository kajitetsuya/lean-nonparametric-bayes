/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.RefinedContraction

/-! # Iid local contraction at the parametric scale and above
GV (2017), Theorem 8.11, pp. 200–202. Squared Hellinger diameters
and one-observation KL and variance witnesses suffice. The sieve
complement can be handled separately by a different prior-mass radius.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {Θ X : Type*} [MeasurableSpace X]

/-- Entropy need only control the band under test. No local entropy cost
is required at points outside that band. -/
theorem hasTestCover_iid_band {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {n : ℕ} {K : Θ → Measure (Fin n → X)} (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)] {A : Set Θ}
    (hk : ∀ θ ∈ A, K θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ ∈ A, q θ ≪ M)
    {s H E : ℝ} (hs : 0 ≤ s) (he : E ≤ n*s)
    (hc : HasCells A (fun θ η => (hellingerSq (q θ) (q η)).toReal) s H)
    (hd : ∀ θ ∈ A, 12*s ≤ (hellingerSq P (q θ)).toReal) :
    HasTestCover (sampleLaw P n) K A H E := by
  suffices h : HasTestCover (sampleLaw P n) K (A ∩ A) H E by simpa using h
  apply hc.hasTestCover_min
  intro θ hθ
  have hsep := mul_le_mul_of_nonneg_left (hd θ hθ.1) (Nat.cast_nonneg n)
  have hn := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs
  let U := {η | η ∈ A ∩ A ∧ (hellingerSq (q θ) (q η)).toReal ≤ s}
  have hu : E ≤ (∑ _i : Fin n, (hellingerSq P (q θ)).toReal) / 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hv (η) (hη : η ∈ U) :
      E + ∑ _i : Fin n, (hellingerSq (q θ) (q η)).toReal ≤
      (∑ _i : Fin n, (hellingerSq (q θ) P).toReal) / 6 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hellingerSq_swap_of_ac (hq θ hθ.1) hp]
    linarith [mul_le_mul_of_nonneg_left hη.2 (Nat.cast_nonneg n)]
  have ht := testable_product_ball (P := fun _ : Fin n => P) (Q := fun _ => q θ)
    (M := fun _ => M) (A := U) (K := K) (fun _ => hp) (fun _ => hq θ hθ.1)
    (fun η _ => q η) (fun η hη => hk η hη.1.1) (fun η hη _ => hq η hη.1.1)
    hu hv (c := 1) one_ne_zero ENNReal.one_ne_top
  simpa only [inv_one,one_mul] using ht

/-- A refined iid theorem. The shell mass exponent is one half the
testing exponent. The single-observation information radius is r²,
and the geometric constants are exposed through c. -/
theorem contracts_iid_local [MeasurableSpace Θ]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {π : ℕ → Measure Θ} [∀ n, IsFiniteMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hp : P ≪ M) (hq : ∀ θ, q θ ≪ M)
    (d : Θ → ℝ) (hd : Measurable d) (S : ℕ → Set Θ) (hs : ∀ n, MeasurableSet (S n))
    (hoff : Rejects atTop (fun n => sampleLaw P n) R (fun n => (S n)ᶜ))
    {r : ℕ → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hv : ∀ᶠ n : ℕ in atTop, b ≤ n * r n ^ 2)
    (J : ℕ)
    (h : ∀ᶠ n in atTop, ∃ W : Set Θ, MeasurableSet W ∧ 0 < π n W ∧
      (∀ θ ∈ W, InKLRegion P (q θ) (ENNReal.ofReal (r n ^ 2)) (ENNReal.ofReal (r n ^ 2))) ∧
      (∀ j : ℕ, J ≤ j → HasCells (band (S n) d (j*r n))
        (fun θ η => (hellingerSq (q θ) (q η)).toReal)
        (6*c*(j*r n)^2) (n*r n^2)) ∧
      (∀ θ ∈ S n, 72*c*(d θ)^2 ≤ (hellingerSq P (q θ)).toReal) ∧
      ∀ j : ℕ, J ≤ j → π n (band (S n) d (j*r n)) ≤
        π n W * ENNReal.ofReal (Real.exp (3*c*(n*r n^2)*j^2))) :
    Contracts atTop (fun n => sampleLaw P n) R (fun _ θ => ENNReal.ofReal (d θ))
      (fun n => ENNReal.ofReal (r n)) := by
  refine contracts_of_local_bands hR (fun _ => d) (fun _ => hd) S hs hoff hc hb hr hv J ?_
  filter_upwards [h,hr] with n hn he
  obtain ⟨W,hW,hw,hkℓ,hC,hD,hπ⟩ := hn
  refine ⟨W,hW,hw,?_,?_,hπ⟩
  · intro θ hθ
    simp only [hk]
    exact exists_iid_information (sq_nonneg _) n (hkℓ θ hθ)
  intro j hj
  refine hasTestCover_iid_band q (fun θ _ => hk n θ) hp (fun θ _ => hq θ) (by positivity)
    (by exact le_of_eq (by ring)) (hC j hj) ?_
  intro θ hθ
  refine le_trans ?_ (hD θ hθ.1)
  have hu : ((j:ℝ)*r n)^2 ≤ (d θ)^2 :=
    pow_le_pow_left₀ (by positivity) hθ.2.1.le _
  nlinarith [mul_le_mul_of_nonneg_left hu hc.le]

end NonparametricBayes
