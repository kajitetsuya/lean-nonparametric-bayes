/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HellingerTests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exponential likelihood moments from Hellinger and power tails

An alternative input to GV (2017), Problems 8.6 and 8.8, p. 230, based on
Kaji (2026), Theorem 1. The positive scale only needs an upper bound when
passing from power tails to the Bernstein functional.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

/-- A signed Taylor bound retaining the factor one half, also for negative inputs. -/
theorem exp_le_bernstein (δ t : ℝ) :
    Real.exp (δ*t) ≤ 1 + δ*t + bernsteinKernel δ t / 2 := by
  unfold bernsteinKernel
  rcases le_total 0 (δ*t) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    have hs := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
    rw [Real.sinh_eq, neg_neg] at hs
    linarith

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A finite Bernstein functional bounds the log moment generating function.
The coefficient δ can be signed. No bounded likelihood ratio is needed. -/
theorem likelihood_mgf_le (hk : FiniteKL P Q) {δ : ℝ} (hb : bernsteinSq P Q δ ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P Q x)) ∂P) ≤
      ENNReal.ofReal (Real.exp (δ * (kl P Q).toReal + (bernsteinSq P Q δ).toReal / 2)) := by
  let g := fun x => bernsteinKernel δ (llr P Q x)
  have hg : Measurable g := by unfold g bernsteinKernel; fun_prop
  have hgn : 0 ≤ᵐ[P] g := .of_forall fun x => bernsteinKernel_nonneg _ _
  have he : bernsteinSq P Q δ = ∫⁻ x, ENNReal.ofReal (g x) ∂P :=
    bernsteinSq_of_ac (absolutelyContinuous_finiteKL hk) δ
  have hi : Integrable g P :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hgn).mp
      (he ▸ hb)
  have hmean : (bernsteinSq P Q δ).toReal = ∫ x, g x ∂P := by
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hi hgn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hgn)]
  let u := fun x => 1 + δ * llr P Q x + g x / 2
  have hu : Integrable u P :=
    ((integrable_const _).add ((finiteKL_integrable_llr hk).const_mul δ)).add (hi.div_const 2)
  have hub (x) : Real.exp (δ * llr P Q x) ≤ u x := exp_le_bernstein _ _
  have hn : 0 ≤ᵐ[P] u := .of_forall fun x => (Real.exp_pos _).le.trans (hub x)
  apply le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hub x))
  rw [← ofReal_integral_eq_lintegral_ofReal hu hn, hmean, kl_toReal_eq_integral_llr P Q hk]
  apply ENNReal.ofReal_le_ofReal
  unfold u
  have hlin : Integrable (fun x => 1 + δ * llr P Q x) P :=
    (integrable_const _).add ((finiteKL_integrable_llr hk).const_mul δ)
  rw [integral_add hlin
      (hi.div_const 2), integral_add (integrable_const _) ((finiteKL_integrable_llr hk).const_mul δ),
    integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
  exact le_trans (by linarith : (1:ℝ) + δ * (∫ x, llr P Q x ∂P) + (∫ x, g x ∂P)/2 ≤
    δ * (∫ x, llr P Q x ∂P) + (∫ x, g x ∂P)/2 + 1) (Real.add_one_le_exp _)

end NonparametricBayes
