/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.KLContraction
public import NonparametricBayes.Testing.IID

/-! # Refined iid contraction with a KL-only denominator
GV (2017), Theorem 8.11, pp. 200–202. The covering radii are stated
for external centers. The local test can use a different discrepancy
from the one defining the contraction bands.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {Θ X Y : Type*} [MeasurableSpace X]

theorem hasTestCover_of_external {A : Set Θ} {P : Measure X} {Q : Θ → Measure X}
    {d : Θ → Θ → ℝ} {e : Y → Θ → ℝ} {r H E : ℝ}
    {C : Finset Y} (hc : (C.card : ℝ) ≤ Real.exp H) (hn : StrictNet A e (r/2) C)
    (hd : ∀ y, ∀ x ∈ A, ∀ z ∈ A, d x z ≤ e y x + e y z)
    (ht : ∀ x ∈ A, Testable P Q {z | z ∈ A ∧ d x z < r}
      (ENNReal.ofReal (Real.exp (-E))) (ENNReal.ofReal (Real.exp (-E)))) :
    HasTestCover P Q A H E := by
  obtain ⟨F,hF,hc',hu⟩ := hn.exists_recenter (Subset.refl A) (fun y _ => hd y)
  rw [add_halves] at hc'
  let f := (Fintype.equivFin (↥F)).symm
  refine ⟨_,fun i => {z | d (f i) z < r},?_,?_, fun i => ht _ (hF (f i).property)⟩
  · simpa using (Nat.cast_le.mpr hu).trans hc
  intro z hz
  obtain ⟨x,hx,hs⟩ := hc' z hz
  exact ⟨f.symm ⟨x,hx⟩,by simpa using hs⟩

theorem contracts_iid_kl_local [MeasurableSpace Θ]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : ℕ → Measure Θ} [∀ n, IsFiniteMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (loss : Θ → ℝ) (hd : Measurable loss) (S : ℕ → Set Θ) (hs : ∀ n, MeasurableSet (S n))
    (hoff : Rejects atTop (fun n => sampleLaw P n) R (fun n => (S n)ᶜ))
    (d : Θ → Θ → ℝ) (e : Y → Θ → ℝ)
    (htri : ∀ y x z, d x z ≤ e y x + e y z)
    {r : ℕ → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hv : ∀ᶠ n : ℕ in atTop, b ≤ n * r n ^ 2)
    (ρ : ℕ → ℕ → ℝ) (J : ℕ)
    (h : ∀ᶠ n in atTop, ∃ W : Set Θ, MeasurableSet W ∧ 0 < π n W ∧
      (∀ θ ∈ W, K n θ = sampleLaw (q θ) n ∧
        FiniteKL P (q θ) ∧ (kl P (q θ)).toReal ≤ r n ^ 2) ∧
      ∀ j : ℕ, J ≤ j →
        (∃ C : Finset Y, (C.card : ℝ) ≤ Real.exp (n*r n^2) ∧
          StrictNet (band (S n) loss (j*r n)) e (ρ n j/2) C) ∧
        (∀ x ∈ band (S n) loss (j*r n), Testable (sampleLaw P n) (K n)
          {z | z ∈ band (S n) loss (j*r n) ∧ d x z < ρ n j}
          (ENNReal.ofReal (Real.exp (-(c*n*(j*r n)^2))))
          (ENNReal.ofReal (Real.exp (-(c*n*(j*r n)^2))))) ∧
        π n (band (S n) loss (j*r n)) ≤
          π n W * ENNReal.ofReal (Real.exp (c*n*(j*r n)^2/2))) :
    Contracts atTop (fun n => sampleLaw P n) R (fun _ θ => ENNReal.ofReal (loss θ))
      (fun n => ENNReal.ofReal (r n)) := by
  refine contracts_of_kl_bands hR (fun _ => loss) (fun _ => hd) S hs hoff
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
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  · intro j hj
    obtain ⟨⟨C,hN,hc'⟩,ht',_⟩ := ht j hj
    rw [show 6*(c/6)*(n*r n^2)*(j:ℝ)^2 = c*n*(j*r n)^2 by ring]
    exact hasTestCover_of_external hN hc' (fun y x _ z _ => htri y x z) ht'
  · intro j hj
    rw [show 3*(c/6)*(n*r n^2)*(j:ℝ)^2 = c*n*(j*r n)^2/2 by ring]
    exact (ht j hj).2.2

end NonparametricBayes
