/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PosteriorCells
public import NonparametricBayes.SpeciesSampling.ProcessIntegrals

/-! # Integrals under random measures with an envelope
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The integral of a function under a random measure is set to zero if the envelope is not integrable. With this convention, the integral of the envelope is an envelope of the integrals for every measure. Under a mixture, the integral is the weighted sum of the integrals under the components if the envelope is integrable under every component.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open NonparametricBayes.RandomMoments NonparametricBayes.RandomMixture
namespace NonparametricBayes.SpeciesSampling

open BridgeLimit (atMeasure measurable_atMeasure)

variable {S : Type*} [MeasurableSpace S]

/-- The integral of a function, or zero if the envelope `F` is not integrable. -/
def cutMean (F f : S → ℝ) (P : ProbabilityMeasure S) : ℝ := {P : ProbabilityMeasure S | Integrable F (P : Measure S)}.indicator (atMeasure f) P

variable {F f : S → ℝ}

theorem cutMean_eq_atMeasure {P : ProbabilityMeasure S} (h : Integrable F (P : Measure S)) :
    cutMean F f P = atMeasure f P :=
      indicator_of_mem (s := {P : ProbabilityMeasure S | Integrable F (P : Measure S)}) h _

theorem cutMean_eq_zero {P : ProbabilityMeasure S} (h : ¬Integrable F (P : Measure S)) :
    cutMean F f P = 0 :=
      indicator_of_notMem (s := {P : ProbabilityMeasure S | Integrable F (P : Measure S)}) h _

theorem measurableSet_integrable (hF : Measurable F) : MeasurableSet {P : ProbabilityMeasure S | Integrable F (P : Measure S)} := by
  have h : {P : ProbabilityMeasure S | Integrable F (P : Measure S)} = {P : ProbabilityMeasure S | total (fun x => ‖F x‖ₑ) P < ∞} := by
    ext P
    exact ⟨fun h => h.2,fun h => ⟨hF.aestronglyMeasurable,h⟩⟩
  rw [h]
  exact measurableSet_lt (measurable_total hF.eNorm) measurable_const

theorem measurable_cutMean (hF : Measurable F) (hf : Measurable f) : Measurable (cutMean F f) := (measurable_atMeasure hf).indicator (measurableSet_integrable hF)

theorem cutMean_nonneg (hF₀ : ∀ x, 0 ≤ F x) (P : ProbabilityMeasure S) : 0 ≤ cutMean F F P := indicator_nonneg (fun _ _ => integral_nonneg hF₀) P

/-- The integral of the envelope is an envelope of the integrals. -/
theorem abs_cutMean_le (hf : ∀ x, abs (f x) ≤ F x) (P : ProbabilityMeasure S) : abs (cutMean F f P) ≤ cutMean F F P := by
  by_cases h : Integrable F (P : Measure S)
  · rw [cutMean_eq_atMeasure h,cutMean_eq_atMeasure h]
    exact norm_integral_le_of_norm_le (f := f) h (ae_of_all _ hf)
  · rw [cutMean_eq_zero h,cutMean_eq_zero h,abs_zero]

theorem cutMean_ae {ρ : Measure (ProbabilityMeasure S)}
    (h : ∀ᵐ P : ProbabilityMeasure S ∂ρ, Integrable F (P : Measure S)) (f : S → ℝ) :
      cutMean F f =ᵐ[ρ] atMeasure f := h.mono fun _ hP => cutMean_eq_atMeasure hP

theorem cutMean_eq (hF : Measurable F) (hf : Measurable f) (y : S) : cutMean F f (pointMass y) =
    f y := by
  rw [cutMean_eq_atMeasure (integrable_dirac' hF.stronglyMeasurable (by finiteness))]
  exact integral_dirac' f y hf.stronglyMeasurable

/-- The integral under a mixture. The envelope has to be integrable under every component, also under the components with weight zero. -/
theorem cutMean_eq_sum {I : Type*} [Fintype I] [Nonempty I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {P : I → ProbabilityMeasure S} (hP : ∀ i, Integrable F (P i : Measure S))
      (hf : Measurable f) (hf₁ : ∀ x, abs (f x) ≤ F x) :
    cutMean F f (mixture (w,P)) = ∑ i, w i*cutMean F f (P i) := by
  have hi (i : I) : Integrable f (P i : Measure S) := (hP i).mono' hf.aestronglyMeasurable (ae_of_all _ hf₁)
  have h : Integrable F (mixture (w,P) : Measure S) := by
    rw [mixture_coe hw hs]
    exact integrable_finsetSum_measure.mpr fun i _ => (hP i).smul_measure ENNReal.ofReal_ne_top
  rw [cutMean_eq_atMeasure h]
  simp only [cutMean_eq_atMeasure (hP _)]
  unfold BridgeLimit.atMeasure
  rw [mixture_coe hw hs,integral_finsetSum_measure fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i),smul_eq_mul]

end NonparametricBayes.SpeciesSampling
