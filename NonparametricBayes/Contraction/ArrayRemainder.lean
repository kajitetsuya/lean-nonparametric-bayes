/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ProductWitness

/-! # The two remaining-mass criteria for independent arrays
GV (2017), Theorem 8.23, (8.28), p. 209. The witness radius may
be unrelated to the covering radius. Coordinates and their sample
spaces may vary along any filter.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {I : Type*} {L : Filter I} {J : I → Type*} [∀ i, Fintype (J i)]
    {X : ∀ i, J i → Type*} [∀ i j, MeasurableSpace (X i j)]
    {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (∀ j, X i j)]
    {P : ∀ i j, Measure (X i j)} [∀ i j, IsProbabilityMeasure (P i j)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (∀ j, X i j)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (∀ j, X i j) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {δ : I → ℝ≥0∞}

theorem rejects_independentArray_of_kl (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (q : ∀ i, Θ i → ∀ j, Measure (X i j)) [∀ i θ j, IsProbabilityMeasure (q i θ j)]
    {D v : I → ℝ} (hd : Tendsto D L atTop) (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, 0 ≤ v i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, K i θ = Measure.pi (q i θ) ∧
        (∑ j, kl (P i j) (q i θ j)) ≤ ENNReal.ofReal (v i)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(D i*v i))) * π i (W i) * δ i) :
    Rejects L (fun i => Measure.pi (P i)) R A := by
  refine rejects_of_kl_ratio hR hδ hd (W := W) (t := v) ?_
  filter_upwards [h] with i hi
  obtain ⟨hv,hw,hp,hm,hA⟩ := hi
  refine ⟨hv,hw,hp,fun θ hθ => ?_,hA⟩
  rw [(hm θ hθ).1]
  exact finiteKL_pi_and_toReal_kl_le hv (hm θ hθ).2

theorem rejects_independentArray_of_moment (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (q : ∀ i, Θ i → ∀ j, Measure (X i j)) [∀ i θ j, IsProbabilityMeasure (q i θ j)]
    {k : ℝ} (hk : 2 ≤ k) {ε : I → ℝ} (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, 0 < ε i ∧ 0 < Fintype.card (J i) ∧
      MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, K i θ = Measure.pi (q i θ) ∧
        (∑ j, kl (P i j) (q i θ j)) ≤ ENNReal.ofReal (Fintype.card (J i)*(ε i)^2) ∧
        ∃ hf : ∀ j, FiniteKL (P i j) (q i θ j),
          ENNReal.ofReal (productMomentConstant k) *
            (∑ j, centeredLogMoment (P i j) (q i θ j) k (hf j)) ≤
            ENNReal.ofReal (Fintype.card (J i)*(ε i)^k)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*(Fintype.card (J i)*(ε i)^2)))) *
        π i (W i) * δ i) :
    Rejects L (fun i => Measure.pi (P i)) R A := by
  refine rejects_of_moment_ratio hR hδ (W := W) (k := fun _ => k)
    (t := fun i => Fintype.card (J i)*(ε i)^2) ?_
  filter_upwards [h] with i hi
  obtain ⟨he,hn,hw,hp,hm,hA⟩ := hi
  refine ⟨by positivity,by linarith,hw,hp,fun θ hθ => ?_,hA⟩
  obtain ⟨heq,hu,hf,hv⟩ := hm θ hθ
  unfold centeredLogMoment
  rw [heq]
  exact exists_array_moment_witness he hk hn hu hf hv

end NonparametricBayes
