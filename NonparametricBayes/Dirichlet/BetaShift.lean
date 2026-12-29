/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Beta

/-! # Beta size bias and its moment recursion
GV (2017), Appendix G, pp. 562–564. Use Mathlib's density on the real
line. The multiplication form avoids dividing extended-valued integrals.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem betaMeasure_support (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Icc 0 1 := by
  rw [ae_iff]
  change betaMeasure a b (Icc 0 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ (measurableSet_Icc.compl)]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro x hx
  by_cases h : 0 < x
  · exact betaPDF_eq_zero_of_one_le (le_of_not_gt fun h' => hx ⟨h.le,h'.le⟩)
  exact betaPDF_eq_zero_of_nonpos (le_of_not_gt h)

theorem betaPDF_shift_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    betaPDF a b x * ENNReal.ofReal x * ENNReal.ofReal (a+b) =
      betaPDF (a+1) b x * ENNReal.ofReal a := by
  by_cases h : 0 < x ∧ x < 1
  · rw [betaPDF_of_pos_lt_one h.1 h.2, betaPDF_of_pos_lt_one h.1 h.2,
      ← ENNReal.ofReal_mul' h.1.le, ← ENNReal.ofReal_mul' (add_pos ha hb).le,
      ← ENNReal.ofReal_mul' ha.le]
    congr 1
    have h₁ := Real.Gamma_pos_of_pos ha
    have h₂ := Real.Gamma_pos_of_pos hb
    have h₃ := Real.Gamma_pos_of_pos (add_pos ha hb)
    rw [beta, beta, add_sub_cancel_right, Real.rpow_sub_one h.1.ne',
      Real.Gamma_add_one ha.ne', add_right_comm a 1 b,
      Real.Gamma_add_one (add_pos ha hb).ne']
    field_simp [h.1.ne']
  simp [betaPDF_eq,h]

theorem lintegral_betaMeasure_eq {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal x ^ (n+1) ∂betaMeasure a b) * ((a+b : ℝ≥0) : ℝ≥0∞) =
      (∫⁻ x, ENNReal.ofReal x ^ n ∂betaMeasure (a+1 : ℝ≥0) b) * a := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm (u : ℝ) : Measurable (betaPDF u b) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaMeasure, betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hm _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (hm _) (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top, ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro x
  have hh := betaPDF_shift_eq ha' hb' x
  rw [← NNReal.coe_add, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at hh
  rw [NNReal.coe_add, NNReal.coe_one, pow_succ]
  calc
    _ = ENNReal.ofReal x ^ n * (betaPDF a b x * ENNReal.ofReal x * ((a+b : ℝ≥0) : ℝ≥0∞)) := by ac_rfl
    _ = _ := by rw [hh]; ac_rfl

end NonparametricBayes
