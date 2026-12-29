/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LocalIID

/-! # Contraction for rows of independent observations with local bounds
The truth, the model, the prior, and the number of observations may change along any filter. A generalization of
`contracts_iid_local`, after GV (2017), Theorem 8.11, pp. 200–202.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

open Hellinger
theorem contracts_iid_local_rows {ι : Type*} {l : Filter ι} {m : ι → ℕ} {Θ X : ι → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin (m n) → X n)]
    {P M : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)] [∀ n, SigmaFinite (M n)]
    {π : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (π n)]
    {K : ∀ n, Kernel (Θ n) (Fin (m n) → X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin (m n) → X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : ∀ n, Θ n → Measure (X n)) [∀ n θ, IsProbabilityMeasure (q n θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q n θ) (m n)) (hp : ∀ n, P n ≪ M n) (hq : ∀ n θ, q n θ ≪ M n)
    (d : ∀ n, Θ n → ℝ) (hd : ∀ n, Measurable (d n)) (S : ∀ n, Set (Θ n)) (hs : ∀ n, MeasurableSet (S n))
    (hoff : Rejects l (fun n => sampleLaw (P n) (m n)) R (fun n => (S n)ᶜ))
    {r : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ n in l, 0 < r n) (hv : ∀ᶠ n in l, b ≤ m n * r n ^ 2)
    (J : ℕ)
    (h : ∀ᶠ n in l, ∃ W : Set (Θ n), MeasurableSet W ∧ 0 < π n W ∧
      (∀ θ ∈ W, InKLRegion (P n) (q n θ) (ENNReal.ofReal (r n ^ 2)) (ENNReal.ofReal (r n ^ 2))) ∧
      (∀ j : ℕ, J ≤ j → HasCells (band (S n) (d n) (j*r n))
        (fun θ η => (hellingerSq (q n θ) (q n η)).toReal)
        (6*c*(j*r n)^2) (m n*r n^2)) ∧
      (∀ θ ∈ S n, 72*c*(d n θ)^2 ≤ (hellingerSq (P n) (q n θ)).toReal) ∧
      ∀ j : ℕ, J ≤ j → π n (band (S n) (d n) (j*r n)) ≤
        π n W * ENNReal.ofReal (Real.exp (3*c*(m n*r n^2)*j^2))) :
    Contracts l (fun n => sampleLaw (P n) (m n)) R (fun n θ => ENNReal.ofReal (d n θ))
      (fun n => ENNReal.ofReal (r n)) := by
  refine contracts_of_local_bands hR d hd S hs hoff hc hb hr hv J ?_
  filter_upwards [h,hr] with n hn he
  obtain ⟨W,hW,hw,hkℓ,hC,hD,hπ⟩ := hn
  refine ⟨W,hW,hw,?_,?_,hπ⟩
  · intro θ hθ
    simp only [hk]
    exact exists_iid_information (sq_nonneg _) (m n) (hkℓ θ hθ)
  intro j hj
  refine hasTestCover_iid_band (q n) (fun θ _ => hk n θ) (hp n) (fun θ _ => hq n θ) (by positivity)
    (by exact le_of_eq (by ring)) (hC j hj) ?_
  intro θ hθ
  refine le_trans ?_ (hD θ hθ.1)
  have hu : ((j:ℝ)*r n)^2 ≤ (d n θ)^2 :=
    pow_le_pow_left₀ (by positivity) hθ.2.1.le _
  nlinarith [mul_le_mul_of_nonneg_left hu hc.le]

end NonparametricBayes
