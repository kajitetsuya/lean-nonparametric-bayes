/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.Localization

/-! # Assemble distinct likelihood, prior, and concentration assumptions
GV (2017), Theorems 12.8–9, pp. 371–376. The sampling events are fixed before projection and need not have measurable suprema.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {θ s I G c U t : ℝ} {π₀ : Measure ℝ} [IsFiniteMeasure π₀]
    {K : Kernel ℝ X} [IsMarkovKernel K] {A : Set ℝ} {S : Set (ℝ × X)}
    {p : ℝ → ℝ} {L : ℝ × X → ℝ≥0∞} {Q : Measure ℝ}
    {Λ : Measure Y} {g : Y → ℝ≥0∞} {T : ℝ → X → Y} {D : ℝ → Set Y}
    {M : Measure (ℝ × X)} [IsProbabilityMeasure M]

/-- The likelihoods are measurable with finite and positive evidence, and `Q` is the resulting
marginal posterior. -/
def ValidRow (π₀ : Measure ℝ) [IsFiniteMeasure π₀] (K : Kernel ℝ X) [IsMarkovKernel K]
    (Q : Measure ℝ) (M : Measure (ℝ × X)) (L : ℝ × X → ℝ≥0∞) (Λ : Measure Y)
    (g : Y → ℝ≥0∞) :=
  Measurable L ∧ Measurable g ∧ (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ ∧
    (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤ ∧ Q = (weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst

/-- For every parameter in `A`, the shifted nuisance set `D z` keeps all but a fraction `t` of the
integrated likelihood. -/
def ImageMass (Λ : Measure Y) (g : Y → ℝ≥0∞) (D : ℝ → Set Y) (A : Set ℝ) (t : ℝ) :=
  ∀ z ∈ A, ENNReal.ofReal (1-t)*(∫⁻ y, g y ∂Λ) ≤ ∫⁻ y in D z, g y ∂Λ

/-- The quadratic expansion of the likelihood holds on every slice in `A`, with an error
proportional to the local weight. -/
def UniformLAN (K : Kernel ℝ X) (S : Set (ℝ × X)) (T : ℝ → X → Y)
    (L : ℝ × X → ℝ≥0∞) (g : Y → ℝ≥0∞) (A : Set ℝ) (θ s I G t : ℝ) :=
  ∀ z ∈ A, LAN (K z) (Prod.mk z ⁻¹' S) (T z) (fun x => L (z,x)) g
    (quadratic θ s I G z) (t*weight θ s z)

/-- For every parameter in `A`, the shift `T z` moves the conditional nuisance prior to `Λ` up to
an error proportional to the local weight. -/
def UniformTransport (K : Kernel ℝ X) (S : Set (ℝ × X)) (T : ℝ → X → Y) (Λ : Measure Y)
    (D : ℝ → Set Y) (A : Set ℝ) (θ s t : ℝ) :=
  ∀ z ∈ A, Measurable (T z) ∧
    Transport (K z) (Prod.mk z ⁻¹' S) (T z) Λ (D z) (t*weight θ s z)

theorem slices_assemble (hv : ValidRow π₀ K Q M L Λ g) (hp : Measurable p) (hp₀ : 0 < p θ)
    (ha : MeasurableSet A) (hS : MeasurableSet S) (hs : 0 < s) (ht : 0 < t) (hi : c ≤ I)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity (fun z => ENNReal.ofReal (p z)))
    (hf : Flat (fun z => ENNReal.ofReal (p z)) (ENNReal.ofReal (p θ)) A (t/3))
    (hG : |G| ≤ U) (he : (target θ s I G).real Aᶜ ≤ t)
    (hw : 1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S))
    (hD : ImageMass Λ g D A t) (hl : UniformLAN K S T L g A θ s I G (t/3))
    (hm : UniformTransport K S T Λ D A θ s (t/3)) :
    Slices π₀ K Q L Λ g θ s I G c U t := by
  obtain ⟨hL,hg,h₀,h₁,hq⟩ := hv
  have he₀ : 0 < ENNReal.ofReal (p θ) := ENNReal.ofReal_pos.mpr hp₀
  refine ⟨M,inferInstance,A,S,_,_,hs,hi,hG,ha,hS,hL,hp.ennreal_ofReal,hπ,h₀,hq,
    hw,he,hf,hg,⟨ENNReal.mul_pos he₀.ne' h₁.1.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁.2⟩,?_⟩
  intro z hz
  exact ⟨T z,D z,_,_,(hm z hz).1,split_errors_le ht
    (show 1 ≤ weight θ s z from le_add_of_nonneg_right (sq_nonneg _)) le_rfl le_rfl,
    hl z hz,(hm z hz).2,hD z hz⟩

end NonparametricBayes.LocalAsymptoticNormality
