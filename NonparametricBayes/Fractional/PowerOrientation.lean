/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.TransformBounds
public import NonparametricBayes.Hellinger.TailIntegration

/-! # Which Hellinger transform normalizes a power likelihood?
GV (2017), (B.5)–(B.7), p. 520 and Theorem 8.43, pp. 227–228.
The law in the numerator receives the power of the likelihood ratio.
The numerator need not be dominated by the truth.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem density_power_cancel_eq {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Ioo (0:ℝ) 1) : y * (x/y)^t = x^t * y^(1-t) := by
  rcases hy.eq_or_lt with e|h
  · subst y
    simp [Real.zero_rpow (sub_pos.mpr ht.2).ne']
  rw [Real.div_rpow hx hy,Real.rpow_sub h,Real.rpow_one]
  ring

theorem lintegral_eq_ofReal_hellingerTransform {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x, ENNReal.ofReal ((Q.rnDeriv P x).toReal^t) ∂P) =
      ENNReal.ofReal (hellingerTransform Q P t) := by
  let M := Q+P
  have hp : P ≪ M := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hq : Q ≪ M := Measure.AbsolutelyContinuous.rfl.add_right _
  have he : (∫⁻ x, ENNReal.ofReal ((Q.rnDeriv P x).toReal^t) ∂P) =
      ∫⁻ x, ENNReal.ofReal (((Q.rnDeriv M x).toReal/(P.rnDeriv M x).toReal)^t) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_eq_div_rnDeriv_add Q P] with x hx
    simp only [M,hx,ENNReal.toReal_div]
  rw [he,lintegral_ofReal_eq_lintegral_density hp (by fun_prop),
    hellingerTransform_eq_integral_transformDensity hq hp]
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_transformDensity Q P M (Ioo_subset_Icc_self ht))
    (Eventually.of_forall fun _ => geometricKernel_nonneg _ _ _)]
  refine lintegral_congr fun x => ?_
  simp only [transformDensity,geometricKernel_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht,
    density_power_cancel_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht]

end NonparametricBayes
