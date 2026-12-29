/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BetaReflection

/-! # Quadratic beta transformation by moment identification
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. All positive symmetric shapes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

def half : ℝ≥0 := ⟨1/2,by norm_num⟩
theorem half_pos : 0 < half := by change (0:ℝ) < 1/2;norm_num

theorem complement_moment_eq {a : ℝ≥0} (ha : 0 < a) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (complement x) ^ (n+1) ∂betaMeasure a a) * ↑(a+half) =
      (∫⁻ x, ENNReal.ofReal (complement x) ^ n ∂betaMeasure (a+1 : ℝ≥0) (a+1 : ℝ≥0)) * a := by
  have hm (u : ℝ) : Measurable (betaPDF u u) := (measurable_betaPDFReal _ _).ennreal_ofReal
  have hf : Measurable complement := by unfold complement;fun_prop
  rw [betaMeasure,betaMeasure,lintegral_withDensity_eq_lintegral_mul _ (hm _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (hm _) (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top,← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro x
  have hh := betaPDF_double_eq (show 0 < (a:ℝ) from ha) x
  change betaPDF a a x * ENNReal.ofReal (complement x) * ENNReal.ofReal (↑(a+half) : ℝ) =
    betaPDF (↑(a+1) : ℝ) (↑(a+1) : ℝ) x * ENNReal.ofReal a at hh
  rw [ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal] at hh
  rw [pow_succ]
  calc
    _ = ENNReal.ofReal (complement x)^n *
      (betaPDF a a x * ENNReal.ofReal (complement x) * ↑(a+half)) := by ac_rfl
    _ = _ := by rw [hh];ac_rfl

theorem complement_moments_eq {a : ℝ≥0} (ha : 0 < a) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (complement x) ^ n ∂betaMeasure a a) =
      ∫⁻ x, ENNReal.ofReal x ^ n ∂betaMeasure a half := by
  induction n generalizing a with
  | zero =>
    have h : 0 < (a:ℝ) := ha
    have := isProbabilityMeasureBeta h h
    have := isProbabilityMeasureBeta h (show 0 < (half:ℝ) from half_pos)
    simp
  | succ n ih =>
    apply (ENNReal.mul_left_inj (by positivity : (↑(a+half):ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).mp
    rw [complement_moment_eq ha,ih (show 0 < a+1 by positivity),
        lintegral_betaMeasure_eq ha half_pos]

theorem map_complement_eq_betaMeasure_half {a : ℝ≥0} (ha : 0 < a) :
    (betaMeasure a a).map complement = betaMeasure a half := by
  have h : 0 < (a:ℝ) := ha
  have := isProbabilityMeasureBeta h h
  have := isProbabilityMeasureBeta h (show 0 < (half:ℝ) from half_pos)
  have hm : Measurable complement := by unfold complement;fun_prop
  exact (law_eq_of_unit_moments hm
    measurable_id ((betaMeasure_support a a).mono fun _ hx => complement_mem_Icc_zero hx)
    (betaMeasure_support a half) (complement_moments_eq ha)).trans Measure.map_id

def splitSign (x : ℝ) := 2*x-1

theorem map_sq_splitSign_eq_betaMeasure_half {a : ℝ≥0} (ha : 0 < a) :
    (betaMeasure a a).map (fun x => (splitSign x)^2) = betaMeasure half a := by
  rw [← map_one_sub_eq_betaMeasure ha half_pos,← map_complement_eq_betaMeasure_half ha,
    Measure.map_map (by fun_prop) (by unfold complement;fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply,complement,splitSign]
  ring

end NonparametricBayes.KieferCoupling
