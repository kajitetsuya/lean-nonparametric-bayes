/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Posterior

@[expose] public section

/-!
# Updating a measure by arbitrary nonnegative weights

Based on GV (2017), (1.1), p. 7. The weights need not be sampling densities.
A separate fallback handles both zero and infinite evidence, including for improper priors.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Totalized normalization. The fallback can depend on the data. -/
def weightedUpdate (π : Measure Θ) (w : Θ → ℝ≥0∞) (fallback : Measure Θ) : Measure Θ :=
  if (∫⁻ θ, w θ ∂π) ∈ Ioo 0 ∞ then (∫⁻ θ, w θ ∂π)⁻¹ • π.withDensity w
  else fallback

variable {π F : Measure Θ} {w : Θ → ℝ≥0∞} {s : Set Θ}

/-- The posterior mass formula on the good set (GV (1.1)). -/
theorem weightedUpdate_apply (h : (∫⁻ θ, w θ ∂π) ∈ Ioo 0 ∞) (hs : MeasurableSet s) :
    weightedUpdate π w F s = (∫⁻ θ in s, w θ ∂π) / ∫⁻ θ, w θ ∂π := by
  rw [weightedUpdate, ite_eq_left h, smul_apply, withDensity_apply _ hs,
    ENNReal.div_eq_inv_mul, smul_eq_mul]

/-- Normalization has mass one, even when the prior has infinite mass. -/
instance (π : Measure Θ) (w : Θ → ℝ≥0∞) (F : Measure Θ) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (weightedUpdate π w F) where
  measure_univ := by
    by_cases h : (∫⁻ θ, w θ ∂π) ∈ Ioo 0 ∞
    · rw [weightedUpdate_apply h MeasurableSet.univ, setLIntegral_univ, ENNReal.div_self h.1.ne' h.2.ne]
    · simp [weightedUpdate, h]

/-- Conditional absolute continuity does not require joint measurability. -/
theorem absolutelyContinuous_weightedUpdate (h : (∫⁻ θ, w θ ∂π) ∈ Ioo 0 ∞) :
    weightedUpdate π w F ≪ π := by
  intro s hs
  rw [weightedUpdate, ite_eq_left h, smul_apply, withDensity_absolutelyContinuous π w hs,
    smul_zero]

/-- Nonnegative measurable weights and an arbitrary measurable fallback give a kernel. -/
def updateKernel (π : Measure Θ) [SFinite π] (w : X → Θ → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) : Kernel X Θ where
  toFun x := weightedUpdate π (w x) (F x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hz : Measurable (fun x => ∫⁻ θ, w x θ ∂π) := hw.lintegral_prod_right
    have hn : Measurable (fun x => ∫⁻ θ in s, w x θ ∂π) := hw.lintegral_prod_right
    simp only [weightedUpdate, apply_ite (fun m : Measure Θ => m s), smul_apply,
      withDensity_apply _ hs, smul_eq_mul]
    exact Measurable.ite (hz measurableSet_Ioo) (hz.inv.mul hn) (F.measurable_coe hs)

@[simp] theorem updateKernel_apply (π : Measure Θ) [SFinite π] (w : X → Θ → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) (x : X) :
    updateKernel π w hw F x = weightedUpdate π (w x) (F x) := rfl

instance (π : Measure Θ) [SFinite π] (w : X → Θ → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) [IsMarkovKernel F] :
    IsMarkovKernel (updateKernel π w hw F) where
  isProbabilityMeasure x := by rw [updateKernel_apply]; infer_instance

end NonparametricBayes
