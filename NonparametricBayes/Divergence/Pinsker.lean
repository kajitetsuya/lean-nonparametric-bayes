/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PinskerScalar
public import NonparametricBayes.Hellinger.Definitions
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Pinsker's inequality with unequal finite masses
GV (2017), Lemma B.1(iii), pp. 517–518. Mathlib tvDist is the full
variation norm. The finite-measure KL includes the mass correction.
-/
@[expose] public section
open MeasureTheory InformationTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem pinsker_test_le (h : FiniteKL P Q) (t : ℝ) :
    2*t*tvDist P Q ≤ (kl P Q).toReal +
      t^2 * ((4 * Q.real univ + 2 * P.real univ) / 3) := by
  have ha := absolutelyContinuous_finiteKL h
  let r := fun x => (P.rnDeriv Q x).toReal
  have hi : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hk : Integrable (fun x => klFun (r x)) Q :=
    (integrable_klFun_rnDeriv_iff ha).mpr (finiteKL_integrable_llr h)
  have hl : Integrable (fun x => 2*t*|1-r x|) Q :=
    ((integrable_const _).sub hi).abs.const_mul _
  have hr : Integrable (fun x => (4+2*r x)/3) Q :=
    ((integrable_const _).add (hi.const_mul _)).div_const _
  have he : (∫ x, 2*t*|1-r x| ∂Q) ≤ ∫ x, klFun (r x) + t^2 * ((4+2*r x)/3) ∂Q :=
    integral_mono hl (hk.add (hr.const_mul _)) (fun x => two_le_klFun ENNReal.toReal_nonneg t)
  rw [integral_const_mul, integral_add hk (hr.const_mul _), integral_const_mul,
    integral_div, integral_add (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_const,smul_eq_mul] at he
  unfold r at he
  rw [Measure.integral_toReal_rnDeriv ha, mul_comm (Q.real univ) 4] at he
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac ha, kl, toReal_klDiv_eq_integral_klFun ha]
  exact he

theorem sq_etvDist_le_ofReal_measureReal_univ (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    etvDist P Q ^ 2 ≤ ENNReal.ofReal ((4 * Q.real univ + 2 * P.real univ) / 3) * kl P Q := by
  let m := (4 * Q.real univ + 2 * P.real univ) / 3
  have hn : 0 ≤ m := by unfold m; positivity
  rcases hn.eq_or_lt with hz|hp
  · have he : 0 = (4 * Q.real univ + 2 * P.real univ) / 3 := hz
    have h₁ : 0 ≤ Q.real univ := measureReal_nonneg
    have h₂ : 0 ≤ P.real univ := measureReal_nonneg
    have hu : P = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← ofReal_measureReal (measure_ne_top P univ), show P.real univ = 0 by linarith,
        ENNReal.ofReal_zero])
    have hv : Q = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← ofReal_measureReal (measure_ne_top Q univ), show Q.real univ = 0 by linarith,
        ENNReal.ofReal_zero])
    simp [hu,hv]
  by_cases hk : kl P Q = ∞
  · rw [hk, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  have hh := pinsker_test_le (show FiniteKL P Q from lt_top_iff_ne_top.mpr hk) (tvDist P Q / m)
  change 2 * (tvDist P Q / m) * tvDist P Q ≤ (kl P Q).toReal + (tvDist P Q / m)^2 * m at hh
  have hle : tvDist P Q ^ 2 ≤ m * (kl P Q).toReal := by
    field_simp at hh
    linarith
  have he := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_pow (by unfold tvDist; exact ENNReal.toReal_nonneg),ofReal_tvDist,
    ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hk] at he
  exact he

theorem sq_etvDist_le_two_mul_kl (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    :
    etvDist P Q ^ 2 ≤ 2 * kl P Q := by
  have h := sq_etvDist_le_ofReal_measureReal_univ P Q
  norm_num at h
  exact h

end NonparametricBayes
