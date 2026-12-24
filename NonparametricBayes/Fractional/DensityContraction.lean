/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.DensityRow
public import NonparametricBayes.Fractional.TiltedContraction

/-! # Misspecified contraction for arbitrary posterior versions
GV (2017), Theorem 8.36, pp. 220–221, both multiplier regimes.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
variable {I : Type*} {L : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]

theorem Rejects.congr_ae {P : ∀ i, Measure (X i)} {R F : ∀ i, Kernel (X i) (Θ i)}
    {A : ∀ i, Set (Θ i)} (h : Rejects L P F A) (he : ∀ᶠ i in L, R i =ᵐ[P i] F i) :
    Rejects L P R A := by
  intro a ha ht
  refine (h a ha ht).congr' ?_
  filter_upwards [he] with i hi
  refine measure_congr ?_
  filter_upwards [hi] with x hx
  simp [hx]

theorem misspecified_contraction {n : I → ℕ}
    {P μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (μ i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {Q : ∀ i, Θ i → Measure (X i)} [∀ i θ, IsProbabilityMeasure (Q i θ)]
    {K : ∀ i, Kernel (Θ i) (Fin (n i) → X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (Fin (n i) → X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Fin (n i) → X i) (Θ i)]
    {p : ∀ i, Θ i → X i → ℝ} {r : ∀ i, X i → ℝ}
    {W S : ∀ i, Set (Θ i)} {d : ∀ i, Θ i → ℝ}
    {u t : I → ℝ} {δ : I → ℝ≥0∞} {J : ℕ}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hr : ∀ i, Measurable (r i))
    (hs : ∀ i, MeasurableSet (S i)) (hd : ∀ i, Measurable (d i))
    (hδ : Tendsto δ L (𝓝 0)) (hR : ∀ᶠ i in L, IsPosterior (π i) (K i) (R i))
    (h : ∀ᶠ i in L, DensityRow (P i) (μ i) (π i) (p i) (r i) (n i) (Q i) (K i)
      (W i) (S i) (d i) (u i) (t i) (δ i) J) :
    Contracts L (fun i => sampleLaw (P i) (n i)) R
      (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (t i)) ∧
    (Tendsto (fun i => (n i:ℝ)*(t i)^2) L atTop →
      ∀ᶠ M : ℝ in atTop, Rejects L (fun i => sampleLaw (P i) (n i)) R
        (fun i => {θ | M*t i ≤ d i θ})) := by
  have hm := fun i => relativeWeight_measurable (hp i) (hr i)
  have hu := (h.and hR).mono fun i hi => hi.1.transfer (hp i) (hr i) hi.2
  have hq := hu.mono fun _ hi => hi.1
  have he := hu.mono fun _ hi => hi.2
  refine ⟨fun M hM => (contracts_tilted R hm hs hd hδ hq M hM).congr_ae he,?_⟩
  intro ht
  exact (rejects_tilted_fixed R hm hs hd hδ hq ht).mono fun _ hj => hj.congr_ae he

end NonparametricBayes
