/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PosteriorRestriction
public import NonparametricBayes.Semiparametric.LocalChart

/-! # Uniform likelihood approximation from a family of fiber comparisons
GV (2017), Theorems 12.8–9, pp. 371–376. The anchor combines the local prior density with the reference integrated likelihood. The conditional laws may vary with the functional value.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : Kernel ℝ X} {Λ : Measure Y} {A : Set ℝ} {S : Set (ℝ × X)}
    {p : ℝ → ℝ≥0∞} {L : ℝ × X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    {θ s I G t κ : ℝ} {p₀ : ℝ≥0∞}

def FiberBounds (K : Kernel ℝ X) (Λ : Measure Y) (A : Set ℝ) (S : Set (ℝ × X))
    (L : ℝ × X → ℝ≥0∞) (g : Y → ℝ≥0∞) (θ s I G t κ : ℝ) : Prop :=
  ∀ z ∈ A, ∃ (T : X → Y) (D : Set Y) (a b : ℝ),
    Measurable T ∧ a+b+t/3 ≤ t*weight θ s z ∧
    LAN (K z) (Prod.mk z ⁻¹' S) T (fun x => L (z,x)) g (quadratic θ s I G z) a ∧
    Transport (K z) (Prod.mk z ⁻¹' S) T Λ D b ∧
    ENNReal.ofReal (1-κ)*(∫⁻ y, g y ∂Λ) ≤ ∫⁻ y in D, g y ∂Λ

theorem FiberBounds.exists_scoreBand_integrated (h : FiberBounds K Λ A S L g θ s I G t κ)
    (hp : Flat p p₀ A (t/3)) (hg : Measurable g)
    (he : p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤) :
    ∃ r : ℝ, 0 < r ∧ LocalAsymptoticNormality.scoreBand θ s I G t κ A (p * integrated K S L) r := by
  let z₀ := p₀ * ∫⁻ y, g y ∂Λ
  have h₀ : 0 < z₀⁻¹ := ENNReal.inv_pos.mpr he.2.ne
  have hu : z₀⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr he.1.ne'
  refine ⟨(z₀⁻¹).toReal,ENNReal.toReal_pos h₀.ne' hu,fun z hz => ?_⟩
  obtain ⟨T,D,a,b,hm,hb,hl,ht,hi⟩ := h z hz
  have ha : ENNReal.ofReal (z₀⁻¹).toReal * z₀ = 1 := by
    rw [ENNReal.ofReal_toReal hu,ENNReal.inv_mul_cancel he.1.ne' he.2.ne]
  exact cancel_anchor_bounds ha (multiply_bounds (fiber_estimate hm hg hl ht hi) (hp z hz) hb)

theorem fiber_chart {π₀ : Measure ℝ} [IsFiniteMeasure π₀] [IsMarkovKernel K]
    {M : Measure (ℝ × X)} [IsProbabilityMeasure M] {c U : ℝ}
    (hs : 0 < s) (hI : c ≤ I) (hu : |G| ≤ U)
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤)
    (hl : 1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S))
    (ht : (target θ s I G).real Aᶜ ≤ t)
    (hf : Flat p p₀ A (t/3))
    (hg : Measurable g) (h₀ : p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤)
    (h : FiberBounds K Λ A S L g θ s I G t t) :
    Chart ((weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst) θ s I G c U t := by
  obtain ⟨r,hr,hb⟩ := h.exists_scoreBand_integrated hf hg h₀
  exact ⟨hs,hI,hu,A,_,r,_,hA,hr,isFiniteMeasure_retained hA hS hL hp hπ he.2,ht,
    captures_map_fst hA hS hL hp hπ he hl,hb⟩

end NonparametricBayes.LocalAsymptoticNormality
