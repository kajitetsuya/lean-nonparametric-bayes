/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.RelativePower

/-! # Fractional normalizers for a dominated experiment
Bhattacharya, Pati, and Yang (2019), §2, pp. 43–45. The common
reference cancels pointwise wherever it is positive and finite.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {r : X → ℝ≥0∞} {a : ℝ}

theorem powerWeight_le (ha : a ∈ Ioo (0:ℝ) 1) (b : ℝ≥0∞) :
    powerWeight b a ≤ 1 + b := by
  rcases le_total b.toReal 1 with h|h
  · have hu := Real.rpow_le_one ENNReal.toReal_nonneg h ha.1.le
    exact (ENNReal.ofReal_le_ofReal hu).trans (by simp)
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le h ha.2.le)).trans ?_
  exact ENNReal.ofReal_toReal_le.trans le_add_self

theorem ae_lintegral_relativePower_lt_top [SigmaFinite μ] (hP : P ≪ μ)
    (hw : Measurable (Function.uncurry w))
    (hq : ∀ᵐ θ ∂π, (∫⁻ x, w x θ ∂μ) ≤ 1)
    (hr : ∀ᵐ x ∂P, r x ∈ Ioo (0:ℝ≥0∞) ∞) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂P, (∫⁻ θ, relativePower w r a x θ ∂π) < ∞ := by
  have he : ∀ᵐ x ∂μ, (∫⁻ θ, w x θ ∂π) < ∞ := by
    apply ae_lt_top hw.lintegral_prod_right
    rw [lintegral_lintegral_swap hw.aemeasurable]
    exact ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) hq) (by simp))
  filter_upwards [hP.ae_le he,hr] with x hx hx'
  refine lt_of_le_of_lt (lintegral_mono (fun θ => powerWeight_le ha (w x θ / r x))) ?_
  simp only [div_eq_mul_inv]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hx'.1.ne')]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top hx
    (ENNReal.inv_ne_top.mpr hx'.1.ne').lt_top⟩

theorem updateKernel_ae_eq_updateKernel (hw : Measurable (Function.uncurry w)) (hr : Measurable r)
    (hx : ∀ᵐ x ∂P, r x ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Kernel X Θ) (a : ℝ) :
    updateKernel π (relativePower w r a) (relativePower_measurable hw hr a) F =ᵐ[P]
      updateKernel π (poweredWeights w a) (measurable_poweredWeights hw a) F := by
  filter_upwards [hx] with x he using weightedUpdate_power_div π (F x) (w x) a he

end NonparametricBayes
