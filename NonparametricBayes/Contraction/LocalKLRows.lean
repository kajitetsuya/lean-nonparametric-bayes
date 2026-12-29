/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LocalKLIID

/-! # Local contraction with Kullback–Leibler neighborhoods for rows of independent observations
The truth, the model, the prior, and the number of observations may change along any filter. A generalization of
`contracts_iid_kl_local`, with the same hypotheses for each index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

open Hellinger

theorem contracts_iid_kl_local_rows {ι : Type*} {l : Filter ι} {m : ι → ℕ} {Θ X Y : ι → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin (m n) → X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {π : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (π n)]
    {K : ∀ n, Kernel (Θ n) (Fin (m n) → X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin (m n) → X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : ∀ n, Θ n → Measure (X n)) [∀ n θ, IsProbabilityMeasure (q n θ)]
    (loss : ∀ n, Θ n → ℝ) (hd : ∀ n, Measurable (loss n)) (S : ∀ n, Set (Θ n)) (hs : ∀ n, MeasurableSet (S n))
    (hoff : Rejects l (fun n => sampleLaw (P n) (m n)) R (fun n => (S n)ᶜ))
    (d : ∀ n, Θ n → Θ n → ℝ) (e : ∀ n, Y n → Θ n → ℝ)
    (htri : ∀ n y x z, d n x z ≤ e n y x + e n y z)
    {r : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ n in l, 0 < r n) (hv : ∀ᶠ n in l, b ≤ m n * r n ^ 2)
    (ρ : ι → ℕ → ℝ) (J : ℕ)
    (h : ∀ᶠ n in l, ∃ W : Set (Θ n), MeasurableSet W ∧ 0 < π n W ∧
      (∀ θ ∈ W, K n θ = sampleLaw (q n θ) (m n) ∧
        FiniteKL (P n) (q n θ) ∧ (kl (P n) (q n θ)).toReal ≤ r n ^ 2) ∧
      ∀ j : ℕ, J ≤ j →
        (∃ C : Finset (Y n), (C.card : ℝ) ≤ Real.exp (m n*r n^2) ∧
          StrictNet (band (S n) (loss n) (j*r n)) (e n) (ρ n j/2) C) ∧
        (∀ x ∈ band (S n) (loss n) (j*r n), Testable (sampleLaw (P n) (m n)) (K n)
          {z | z ∈ band (S n) (loss n) (j*r n) ∧ d n x z < ρ n j}
          (ENNReal.ofReal (Real.exp (-(c*m n*(j*r n)^2))))
          (ENNReal.ofReal (Real.exp (-(c*m n*(j*r n)^2))))) ∧
        π n (band (S n) (loss n) (j*r n)) ≤
          π n W * ENNReal.ofReal (Real.exp (c*m n*(j*r n)^2/2))) :
    Contracts l (fun n => sampleLaw (P n) (m n)) R (fun n θ => ENNReal.ofReal (loss n θ))
      (fun n => ENNReal.ofReal (r n)) := by
  refine contracts_of_kl_bands hR loss hd S hs hoff
    (c := c/6) (by positivity) hb hr hv J ?_
  filter_upwards [h] with n hn
  obtain ⟨W,hW,hw,hi,ht⟩ := hn
  refine ⟨W,hW,hw,?_,?_,?_⟩
  · intro θ hθ
    obtain ⟨he,hf,hu⟩ := hi θ hθ
    rw [he]
    refine ⟨finiteKL_pi (fun _ => hf),?_⟩
    unfold sampleLaw
    rw [kl_eq_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (m n))
  · intro j hj
    obtain ⟨⟨C,hN,hc'⟩,ht',_⟩ := ht j hj
    rw [show 6*(c/6)*(m n*r n^2)*(j:ℝ)^2 = c*m n*(j*r n)^2 by ring]
    exact hasTestCover_of_external hN hc' (fun y x _ z _ => htri n y x z) ht'
  · intro j hj
    rw [show 3*(c/6)*(m n*r n^2)*(j:ℝ)^2 = c*m n*(j*r n)^2/2 by ring]
    exact (ht j hj).2.2

end NonparametricBayes
