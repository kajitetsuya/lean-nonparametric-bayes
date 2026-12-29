/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ArrayRemainder
public import NonparametricBayes.Contraction.ProductBands

/-! # Contraction for triangular arrays of independent observations
GV (2017), Theorem 8.23, p. 209. The prior growth exponent 1/4
and covering radius 1/36 are explicit. Use either rejects_independentArray_of_kl
or rejects_independentArray_of_moment for the complementary event.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem contracts_independentArray {I : Type*} {L : Filter I}
    {J : I → Type*} [∀ i, Fintype (J i)]
    {X : ∀ i, J i → Type*} [∀ i j, MeasurableSpace (X i j)]
    {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (∀ j, X i j)]
    {P M : ∀ i j, Measure (X i j)} [∀ i j, IsProbabilityMeasure (P i j)]
    [∀ i j, SigmaFinite (M i j)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (∀ j, X i j)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (∀ j, X i j) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (q : ∀ i, Θ i → ∀ j, Measure (X i j)) [∀ i θ j, IsProbabilityMeasure (q i θ j)]
    (hp : ∀ i j, P i j ≪ M i j)
    (hK : ∀ i θ, K i θ = Measure.pi (q i θ))
    (hd : ∀ i, Measurable (fun θ => averageHellinger (P i) (q i θ)))
    (S : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    (hq : ∀ i, ∀ θ ∈ S i, ∀ j, q i θ j ≪ M i j)
    (hoff : Rejects L (fun i => Measure.pi (P i)) R (fun i => (S i)ᶜ))
    {r : I → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : ∀ᶠ i in L, 0 < r i) (hv : ∀ᶠ i in L, b ≤ Fintype.card (J i)*(r i)^2)
    {j₀ : ℕ} (hj : 1 ≤ j₀)
    (h : ∀ᶠ i in L, ∃ W : Set (Θ i), MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, (∑ j, kl (P i j) (q i θ j)) ≤ ENNReal.ofReal (Fintype.card (J i)*(r i)^2)) ∧
      (∀ j : ℕ, j₀ ≤ j → π i (band (S i) (fun θ => averageHellinger (P i) (q i θ)) (j*r i)) ≤
        π i W * ENNReal.ofReal (Real.exp (Fintype.card (J i)*(r i)^2*j^2/4))) ∧
      ∀ s > r i, ∃ F : Finset (Θ i), (F.card:ℝ) ≤ Real.exp (Fintype.card (J i)*(r i)^2) ∧
        StrictNet {θ ∈ S i | averageHellinger (P i) (q i θ) < s}
          (fun θ η => averageHellinger (q i θ) (q i η)) (s/36) F) :
    Contracts L (fun i => Measure.pi (P i)) R
      (fun i θ => ENNReal.ofReal (averageHellinger (P i) (q i θ)))
      (fun i => ENNReal.ofReal (r i)) := by
  refine contracts_of_band_costs hR _ hd S hs hoff (by norm_num : (0:ℝ) < 1/432)
    hb hr hv j₀ ?_
  filter_upwards [hr,h] with i hi h'
  obtain ⟨W,hW,hw,hkl,hm,hn⟩ := h'
  refine ⟨W,hW,hw,?_,product_band_costs (hp i) (q i) (fun θ _ => hK i θ) (hq i)
    hi hj hn hm⟩
  intro θ hθ
  rw [hK]
  exact finiteKL_pi_and_toReal_kl_le (by positivity) (hkl θ hθ)

end NonparametricBayes
