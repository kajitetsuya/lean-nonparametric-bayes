/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FiberPrior
public import NonparametricBayes.Posterior.Update

/-! # The retained marginal of an actual joint posterior
GV (2017), Theorem 12.8, p. 371. A rectangular parameterization is unnecessary. A joint measurable localizing set gives arbitrary measurable slices.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X : Type*} [MeasurableSpace X]
    {π₀ : Measure ℝ} [IsFiniteMeasure π₀] {K : Kernel ℝ X} [IsMarkovKernel K]
    {S : Set (ℝ × X)} {L : ℝ × X → ℝ≥0∞} {A : Set ℝ} {p : ℝ → ℝ≥0∞}

/-- The part of `S` whose parameter of interest lies in `A`. -/
def region (A : Set ℝ) (S : Set (ℝ × X)) := S ∩ Prod.fst ⁻¹' A

def integrated (K : Kernel ℝ X) (S : Set (ℝ × X)) (L : ℝ × X → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ z in Prod.mk t ⁻¹' S, L (t,z) ∂K t

def retained (p : ℝ → ℝ≥0∞) (K : Kernel ℝ X) (A : Set ℝ) (S : Set (ℝ × X))
    (L : ℝ × X → ℝ≥0∞) := (volume.restrict A).withDensity (p * integrated K S L)

theorem integrated_eq_lintegral_indicator (K : Kernel ℝ X) (hS : MeasurableSet S) (L : ℝ × X → ℝ≥0∞)
    (t : ℝ) : integrated K S L t = ∫⁻ z, S.indicator L (t,z) ∂K t := by
  rw [integrated,← lintegral_indicator (hS.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro z
  simp only [indicator,mem_preimage]

theorem integrated_measurable (K : Kernel ℝ X) [IsSFiniteKernel K] (hS : MeasurableSet S) (hL : Measurable L) :
    Measurable (integrated K S L) := by
  have he := funext (integrated_eq_lintegral_indicator K hS L)
  rw [he]
  exact (hL.indicator hS).lintegral_kernel_prod_right'

theorem measurableSet_region (hA : MeasurableSet A) (hS : MeasurableSet S) :
    MeasurableSet (region A S) :=
  hS.inter (hA.preimage measurable_fst)

theorem retained_apply (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (K : Kernel ℝ X) [IsMarkovKernel K] {B : Set ℝ} (hB : MeasurableSet B) :
    retained p K A S L B =
      ∫⁻ z in region A S ∩ Prod.fst ⁻¹' B, L z ∂(π₀ ⊗ₘ K) := by
  have he : region A S ∩ Prod.fst ⁻¹' B = S ∩ ((B ∩ A) ×ˢ (univ : Set X)) := by
    ext z
    simp [region,and_assoc,and_comm,and_left_comm]
  rw [he,← Measure.restrict_restrict hS,← lintegral_indicator hS,
    Measure.setLIntegral_compProd (hL.indicator hS) (hB.inter hA) MeasurableSet.univ]
  simp only [setLIntegral_univ,← integrated_eq_lintegral_indicator K hS L]
  rw [retained,withDensity_apply _ hB,← Measure.restrict_restrict hB,hπ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp (integrated_measurable K hS hL) hB]

theorem isFiniteMeasure_retained (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) < ⊤) :
    IsFiniteMeasure (retained p K A S L) := by
  constructor
  rw [retained_apply hA hS hL hp hπ K MeasurableSet.univ]
  exact (setLIntegral_le_lintegral _ _).trans_lt he

end NonparametricBayes.LocalAsymptoticNormality
