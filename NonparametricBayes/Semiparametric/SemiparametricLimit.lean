/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FiberBand

/-! # Expected total variation from conditional prior and LAN hypotheses
GV (2017), Corrected Theorems 12.8 and 12.9, pp. 371–376. The score bound and information floor may depend on the requested failure probability. The input allows nuisance laws depending on the target coordinate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

/-- The hypotheses of the semiparametric limit at one observation, with error `t`: local prior
density, posterior concentration, score, and information bounds, and likelihood comparisons on the
fibers. -/
def Slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π₀ : Measure ℝ) [IsFiniteMeasure π₀] (K : Kernel ℝ X) [IsMarkovKernel K]
    (Q : Measure ℝ) (L : ℝ × X → ℝ≥0∞) (Λ : Measure Y) (g : Y → ℝ≥0∞)
    (θ s I G c U t : ℝ) : Prop :=
  ∃ (M : Measure (ℝ × X)) (_ : IsProbabilityMeasure M) (A : Set ℝ) (S : Set (ℝ × X))
    (p : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞),
    0 < s ∧ c ≤ I ∧ |G| ≤ U ∧ MeasurableSet A ∧ MeasurableSet S ∧ Measurable L ∧
    Measurable p ∧ π₀.restrict A = (volume.restrict A).withDensity p ∧
    (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ ∧
    Q = (weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst ∧
    1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S) ∧
    (target θ s I G).real Aᶜ ≤ t ∧ Flat p p₀ A (t/3) ∧
    Measurable g ∧ p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤ ∧ FiberBounds K Λ A S L g θ s I G t t

theorem Slices.chart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π₀ : Measure ℝ} [IsFiniteMeasure π₀] {K : Kernel ℝ X} [IsMarkovKernel K]
    {Q : Measure ℝ} {L : ℝ × X → ℝ≥0∞} {Λ : Measure Y} {g : Y → ℝ≥0∞}
    {θ s I G c U t : ℝ} (h : Slices π₀ K Q L Λ g θ s I G c U t) :
    Chart Q θ s I G c U t := by
  obtain ⟨M,hM,A,S,p,p₀,hs,hI,hu,hA,hS,hL,hp,hπ,he,rfl,hl,ht,hf,hg,h₀,hb⟩ := h
  exact fiber_chart hs hI hu hA hS hL hp hπ he hl ht hf hg h₀ hb

/-- A sequence, triangular array, or uniform filter of dominated experiments.
For a functional, the prior decomposition is the law of (χ(η),η).
For a product model the kernel K can be the fixed nuisance prior. -/
theorem semiparametric_bernstein_von_mises {J : Type*} {l : Filter J}
    {X Y Ω : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (Q : ∀ j, Kernel (Ω j) ℝ) [∀ j, IsMarkovKernel (Q j)]
    (π₀ : J → Measure ℝ) [∀ j, IsFiniteMeasure (π₀ j)]
    (K : ∀ j, Kernel ℝ (X j)) [∀ j, IsMarkovKernel (K j)]
    (L : ∀ j, Ω j → ℝ × X j → ℝ≥0∞) (Λ : ∀ j, Measure (Y j))
    (g : ∀ j, Ω j → Y j → ℝ≥0∞)
    {θ s I : J → ℝ} {G : ∀ j, Ω j → ℝ} (hm : ∀ j, Measurable (G j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ c U : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      (μ j).real {x | ¬ Slices (π₀ j) (K j) (Q j x) (L j x) (Λ j) (g j x)
        (θ j) (s j) (I j) (G j x) c U t} ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (Q j) (comparison (θ j) (s j) (I j) (hm j))) l (𝓝 0) := by
  refine tendsto_chart μ Q hm ?_
  intro ε he
  obtain ⟨c,U,hc,h₁⟩ := h ε he
  refine ⟨c,U,hc,fun t ht => ?_⟩
  filter_upwards [h₁ t ht] with j hj
  refine (measureReal_mono ?_).trans hj
  intro x hn hs
  exact hn (Slices.chart hs)

end NonparametricBayes.LocalAsymptoticNormality
