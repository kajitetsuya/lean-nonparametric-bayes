/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Posterior
public import NonparametricBayes.Posterior.Update

/-!
# Bayes's rule by disintegration

GV (2017), (1.1), pp. 6–7. Direct verification on measurable rectangles avoids
topological assumptions on both spaces. A density representation need hold only
for prior-almost every parameter.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonparametricBayes
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} {K : Kernel Θ X} {ν : Measure X} {w : X → Θ → ℝ≥0∞}

/-- Any positive outer prior mass of parameters dominating the truth suffices
for transfer to the sampling law (GV §1.3, p. 6). -/
theorem absolutelyContinuous_bind_of_mass {P : Measure X}
    (hm : π {θ | P ≪ K θ} ≠ 0) : P ≪ K ∘ₘ π := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.bind_apply hs K.aemeasurable, lintegral_eq_zero_iff (K.measurable_coe hs)] at hz
  by_contra hp
  apply hm
  apply measure_mono_null _ (ae_iff.mp hz)
  intro θ hθ
  exact fun he => hp (hθ he)

/-- The integrated likelihood is a density of the predictive law. -/
theorem predictive_eq_withDensity [SFinite π] [SFinite ν]
    (hw : Measurable (Function.uncurry w))
    (hd : ∀ᵐ θ ∂π, K θ = ν.withDensity (fun x => w x θ)) :
    K ∘ₘ π = ν.withDensity (fun x => ∫⁻ θ, w x θ ∂π) := by
  ext s hs
  rw [Measure.bind_apply hs K.aemeasurable, withDensity_apply _ hs,
    lintegral_lintegral_swap hw.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hd] with θ hθ
  rw [hθ, withDensity_apply _ hs]

/-- Cancelling the evidence also works at zero because every numerator vanishes.
Only infinite evidence has to be excluded. -/
theorem evidence_mul_update_eq {w : Θ → ℝ≥0∞} {F : Measure Θ} {s : Set Θ}
    (hs : MeasurableSet s) (h : (∫⁻ θ, w θ ∂π) < ∞) :
    (∫⁻ θ, w θ ∂π) * weightedUpdate π w F s = ∫⁻ θ in s, w θ ∂π := by
  by_cases hz : (∫⁻ θ, w θ ∂π) = 0
  · rw [hz, zero_mul]
    exact le_antisymm bot_le ((setLIntegral_le_lintegral s w).trans hz.le)
  rw [weightedUpdate_apply ⟨pos_iff_ne_zero.mpr hz, h⟩ hs, ENNReal.div_eq_inv_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hz h.ne, one_mul]

/-- The update kernel satisfies the joint disintegration identity for every
Markov fallback, even on nonstandard spaces. GV (1.1), p. 7. -/
theorem isPosterior_updateKernel [IsFiniteMeasure π] [IsFiniteKernel K] [SFinite ν]
    (hw : Measurable (Function.uncurry w))
    (hd : ∀ᵐ θ ∂π, K θ = ν.withDensity (fun x => w x θ))
    (F : Kernel X Θ) [IsMarkovKernel F] : IsPosterior π K (updateKernel π w hw F) := by
  have he := predictive_eq_withDensity hw hd
  have hz : Measurable (fun x => ∫⁻ θ, w x θ ∂π) := hw.lintegral_prod_right
  have hfin : (∫⁻ x, ∫⁻ θ, w x θ ∂π ∂ν) ≠ ∞ := by
    have ht := measure_ne_top (K ∘ₘ π) univ
    rwa [he, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at ht
  unfold IsPosterior
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    preimage_swap_prod, Measure.compProd_apply_prod ht hs, he,
    setLIntegral_withDensity_eq_setLIntegral_mul ν hz ((updateKernel π w hw F).measurable_coe ht) hs]
  calc
    _ = ∫⁻ x in s, ∫⁻ θ in t, w x θ ∂π ∂ν := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_lt_top hz hfin] with x hx
      exact evidence_mul_update_eq ht hx
    _ = _ := by
      rw [lintegral_lintegral_swap hw.aemeasurable]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hd] with θ hθ
      rw [hθ, withDensity_apply _ hs]

end NonparametricBayes
