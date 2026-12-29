/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadiusDeviation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # An exponential square moment from two sub-Gaussian tails
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. A reusable probability bound independent of shape and dimension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ}

theorem square_tail_le (h : ∀ t : ℝ, 0 < t → P.real {ω | t < |X ω|} ≤ 2*exp (-t^2/2))
    {t : ℝ} (ht : 1 < t) :
    P {ω | t < exp (X ω ^ 2 / 4)} ≤ ENNReal.ofReal (2*t^(-2:ℝ)) := by
  have hp := log_pos ht
  have ht₀ : 0 < t := by linarith
  have hx := h (√(4*log t)) (by positivity)
  rw [sq_sqrt (by positivity),show -(4*log t)/2 = log t*(-2) by ring,
    ← rpow_def_of_pos ht₀] at hx
  refine (measure_mono ?_).trans (((ENNReal.ofReal_toReal (measure_ne_top P _)).symm).trans_le
    (ENNReal.ofReal_le_ofReal hx))
  intro ω hω
  change t < exp (X ω ^ 2 / 4) at hω
  have he := log_lt_log ht₀ hω
  rw [log_exp] at he
  change √(4*log t) < |X ω|
  exact (sqrt_lt (by positivity) (abs_nonneg _)).mpr (by rw [sq_abs];linarith)

theorem square_moment_le (hm : Measurable X)
    (h : ∀ t : ℝ, 0 < t → P.real {ω | t < |X ω|} ≤ 2*exp (-t^2/2)) :
    (∫⁻ ω, ENNReal.ofReal (exp (X ω ^ 2 / 4)) ∂P) ≤ 3 := by
  let f := fun ω => exp (X ω ^ 2 / 4)
  have hf : Measurable f := by unfold f;fun_prop
  have hj : (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (2*t^(-2:ℝ))) = 2 := by
    have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2) ?_,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    · norm_num
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    positivity
  change (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ _
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun ω => (exp_pos _).le) hf.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans ?_
  have he : (∫⁻ t in Ioc (0:ℝ) 1, P {ω | t < f ω}) ≤ 1 := by
    refine (setLIntegral_mono' (g := fun _ => 1) measurableSet_Ioc
      (fun _ _ => prob_le_one)).trans ?_
    simp
  exact (add_le_add he ((setLIntegral_mono' measurableSet_Ioi
    (fun _ ht => square_tail_le h ht)).trans_eq hj)).trans_eq (by norm_num)

end NonparametricBayes.KieferCoupling
