/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Tactic.Ring

/-! # Centered Gaussian moments through degree four
GV (2017), Lemma 2.7, pp. 20–21. These moments give the conditional
variance of the Gaussian log likelihood for unequal variances.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace NonparametricBayes

theorem hasDerivAt_exp_sq_div_two (v : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (v*x^2/2)) (v*t*exp (v*t^2/2)) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2).exp using 1
  simp only [Pi.pow_apply]
  ring

theorem iteratedDeriv_two_eq (v : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => exp (v*x^2/2)) =
      fun t => (v+v^2*t^2)*exp (v*t^2/2) := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv (fun x : ℝ => exp (v*x^2/2)) =
    (fun x => v*x*exp (v*x^2/2)) from funext fun x => (hasDerivAt_exp_sq_div_two v x).deriv]
  funext t
  exact (((hasDerivAt_id' t).const_mul v).mul (hasDerivAt_exp_sq_div_two v t)).deriv.trans (by ring)

theorem iteratedDeriv_three_exp_mul_sq_div_two (v : ℝ) :
    iteratedDeriv 3 (fun x : ℝ => exp (v*x^2/2)) =
      fun t => (3*v^2*t+v^3*t^3)*exp (v*t^2/2) := by
  rw [iteratedDeriv_succ,iteratedDeriv_two_eq]
  funext t
  have hd := ((((hasDerivAt_id' t).pow 2).const_mul (v^2)).const_add v).mul
    (hasDerivAt_exp_sq_div_two v t)
  exact hd.deriv.trans (by dsimp; ring)

theorem iteratedDeriv_eq_sq (v : ℝ) :
    iteratedDeriv 4 (fun x : ℝ => exp (v*x^2/2)) 0 = 3*v^2 := by
  rw [iteratedDeriv_succ,iteratedDeriv_three_exp_mul_sq_div_two]
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (3*v^2)).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (v^3))).mul (hasDerivAt_exp_sq_div_two v 0)
  exact hd.deriv.trans (by simp)

theorem normal_second_eq (v : ℝ≥0) : (∫ x, x^2 ∂gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem normal_third_eq_zero (v : ℝ≥0) : (∫ x, x^3 ∂gaussianReal 0 v) = 0 := by
  have h := iteratedDeriv_mgf_zero (μ := gaussianReal 0 v) (X := fun x => x) (by simp) 3
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul,zero_add,iteratedDeriv_three_exp_mul_sq_div_two,Pi.pow_apply] at h
  simpa using h.symm

theorem normal_fourth_eq (v : ℝ≥0) : (∫ x, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (μ := gaussianReal 0 v) (X := fun x => x) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul,zero_add,iteratedDeriv_eq_sq,Pi.pow_apply] at h
  exact h.symm

theorem normal_pow_integrable (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x => x^k) (gaussianReal m v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k

end NonparametricBayes
