/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.IIDRows

/-! # Contraction uniformly over a class of truths
A limit along the product of a filter and the filter `⊤` is a limit of the supremum over the second coordinate. The theorem
for rows with this filter gives contraction uniformly over a class of truths. The prior and the posterior do not depend on
the truth. The hypotheses are those of `contracts_iid_rows`, after GV (2017), Theorem 8.9, p. 197, with the constants and the
rates common to the class. The sieves and the prior neighborhoods may depend on the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

open Hellinger

/-- Convergence along a product with the largest filter is uniform convergence. -/
theorem tendsto_uniform_of_product {ι T : Type*} {l : Filter ι} {f : ι → T → ℝ≥0∞}
    (h : Tendsto (fun p : ι × T => f p.1 p.2) (l ×ˢ ⊤) (𝓝 0)) :
    Tendsto (fun i => ⨆ t, f i t) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have he := ENNReal.tendsto_nhds_zero.mp h ε hε
  rw [← principal_univ,eventually_prod_principal_iff] at he
  exact he.mono fun i hi => iSup_le fun t => hi t (mem_univ t)

theorem eventually_product {ι T : Type*} {l : Filter ι} {p : ι → T → Prop} (h : ∀ᶠ i in l, ∀ t, p i t) :
    ∀ᶠ q : ι × T in l ×ˢ ⊤, p q.1 q.2 := by
  rw [← principal_univ,eventually_prod_principal_iff]
  exact h.mono fun i hi t _ => hi t

/-- Contraction with the supremum over the truths inside the limit. -/
def ContractsUniformly {ι T : Type*} {X Θ : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)] (l : Filter ι)
    (P : ∀ i, T → Measure (X i)) (R : ∀ i, Kernel (X i) (Θ i)) (loss : ∀ i, T → Θ i → ℝ≥0∞) (rate : ι → ℝ≥0∞) : Prop :=
  ∀ M : ι → ℝ, Tendsto M l atTop → ∀ δ : ℝ≥0∞, 0 < δ → δ < ∞ →
    Tendsto (fun i => ⨆ t, P i t {x | δ ≤ R i x {θ | ENNReal.ofReal (M i)*rate i ≤ loss i t θ}}) l (𝓝 0)

theorem Contracts.contractsUniformly_uniformly {ι T : Type*} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)] {l : Filter ι}
    {P : ∀ i, T → Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)} {loss : ∀ i, T → Θ i → ℝ≥0∞} {rate : ι → ℝ≥0∞}
    (h : Contracts (l ×ˢ (⊤ : Filter T)) (fun p => P p.1 p.2) (fun p => R p.1) (fun p => loss p.1 p.2) fun p => rate p.1) :
    ContractsUniformly l P R loss rate :=
  fun M hM δ hδ hd => tendsto_uniform_of_product (h (fun p => M p.1) (hM.comp tendsto_fst) δ hδ hd)

/-- Contraction at a rate that holds uniformly over the class `T` of truths. -/
theorem contracts_iid_uniform {ι T : Type*} {l : Filter ι} {m : ι → ℕ} {Θ X : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (Fin (m i) → X i)]
    {P : ∀ i, T → Measure (X i)} [∀ i t, IsProbabilityMeasure (P i t)] {M : ∀ i, Measure (X i)} [∀ i, SigmaFinite (M i)]
    {π : ∀ i, Measure (Θ i)} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ i, Kernel (Θ i) (Fin (m i) → X i)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ i, Kernel (Fin (m i) → X i) (Θ i)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : ∀ i, Θ i → Measure (X i)) [∀ i θ, IsProbabilityMeasure (q i θ)]
    (hK : ∀ n θ, K n θ = sampleLaw (q n θ) (m n))
    (hp : ∀ i t, P i t ≪ M i) (hq : ∀ i θ, q i θ ≪ M i)
    (loss : ∀ i, T → Θ i → ℝ≥0∞) (A S W : ∀ i, T → Set (Θ i)) (ha : ∀ n t, MeasurableSet (A n t))
    {ε w : ι → ℝ} {C D : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ n in l, 0 < ε n ∧ 0 ≤ w n ∧ w n ≤ ε n ^ 2)
    (ht : Tendsto (fun n => (m n:ℝ) * w n) l atTop)
    (hA : ∀ᶠ n in l, ∀ t, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss n t θ} ⊆ A n t)
    (hm : ∀ᶠ n in l, ∀ t, MeasurableSet (W n t) ∧
      ENNReal.ofReal (Real.exp (-(C*(m n*w n)))) ≤ π n (W n t))
    (hkl : ∀ᶠ n in l, ∀ t, ∀ θ ∈ W n t,
      InKLRegion (P n t) (q n θ) (ENNReal.ofReal (w n)) (ENNReal.ofReal (w n)))
    (hs : ∀ᶠ n in l, ∀ t, π n ((S n t)ᶜ) ≤ ENNReal.ofReal (Real.exp (-((C+3)*(m n*w n)))))
    (hcov : ∀ᶠ n in l, ∀ t, HasCells (S n t)
      (fun θ η => (hellingerSq (q n θ) (q n η)).toReal) (ε n ^ 2) (m n * ε n ^ 2))
    (hd : ∀ᶠ n in l, ∀ t, ∀ θ ∈ A n t ∩ S n t,
      6 * (C+3+1) * ε n ^ 2 ≤ (hellingerSq (P n t) (q n θ)).toReal) :
    ContractsUniformly l (fun n t => sampleLaw (P n t) (m n)) R loss (fun n => ENNReal.ofReal (ε n)) :=
  Contracts.contractsUniformly_uniformly
      (contracts_iid_rows (ι := ι × T) (m := fun p => m p.1) (Θ := fun p => Θ p.1)
        (X := fun p => X p.1)
    (P := fun p => P p.1 p.2) (M := fun p => M p.1) (π := fun p => π p.1) (K := fun p => K p.1) (R := fun p => R p.1)
    (fun p => hR p.1) (fun p => q p.1) (fun p => hK p.1) (fun p => hp p.1 p.2) (fun p => hq p.1) (fun p => loss p.1 p.2)
    (fun p => A p.1 p.2) (fun p => S p.1 p.2) (fun p => W p.1 p.2) (fun p => ha p.1 p.2) (ε := fun p => ε p.1) (w := fun p => w p.1) hc
    (tendsto_fst.eventually hr) (ht.comp tendsto_fst) (eventually_product hA) (eventually_product hm) (eventually_product hkl)
    (eventually_product hs) (eventually_product hcov) (eventually_product hd))

end NonparametricBayes
