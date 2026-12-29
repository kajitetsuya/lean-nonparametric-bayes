/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StationaryGrid
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Series representation of the squared exponential kernel
GV (2017), Theorem 11.57, p. 345. The factorial expansion
gives a concrete realization of the process, with convergence
uniform on every compact interval for coefficients of at most
exponential growth.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace NonparametricBayes

def gaussFeature (x : ℝ) (j : ℕ) :=
  exp (-x^2/2)*x^j / √(j.factorial:ℝ)

theorem hasSum_gaussFeature_mul_gaussFeature (x y : ℝ) :
    HasSum (fun j => gaussFeature x j * gaussFeature y j) (squaredExp x y) := by
  have h : HasSum (fun j : ℕ => (x*y)^j / (j.factorial:ℝ)) (exp (x*y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he (j) : gaussFeature x j * gaussFeature y j =
      exp (-x^2/2-y^2/2) * ((x*y)^j/(j.factorial:ℝ)) := by
    rw [gaussFeature,gaussFeature,div_mul_div_comm,← sq,sq_sqrt (by positivity),
      show -x^2/2-y^2/2 = -x^2/2 + -y^2/2 by ring,exp_add,mul_pow]
    ring
  simp_rw [he]
  have ht := h.mul_left (exp (-x^2/2-y^2/2))
  rw [← exp_add,show -x^2/2-y^2/2+x*y = -(x-y)^2/2 by ring] at ht
  exact ht

theorem summable_factorial_root_sum {R : ℝ} (hr : 0 ≤ R) :
    Summable (fun j : ℕ => R^j / √(j.factorial:ℝ)) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((2*R)^2))] with j hj
  have hh : 2*R ≤ √((j:ℝ)+1) := le_sqrt_of_sq_le (by linarith)
  have hf : 0 < (j.factorial:ℝ) := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    sqrt_mul (by positivity),pow_succ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ R^j by positivity)]

def featurePaths := {z : ℕ → ℝ | ∀ᶠ j in atTop, |z j| ≤ 2^j}

def featureDraw (z : ℕ → ℝ) (x : ℝ) :=
  ∑' j, gaussFeature x j * z j

theorem summable_feature_majorant {z : ℕ → ℝ} (hz : z ∈ featurePaths)
    {R : ℝ} (hr : 0 ≤ R) :
    Summable (fun j : ℕ => R^j / √(j.factorial:ℝ) * |z j|) := by
  apply (summable_factorial_root_sum (show 0 ≤ R*2 by positivity)).of_norm_bounded_eventually_nat
  filter_upwards [show ∀ᶠ j in atTop, |z j| ≤ 2^j from hz] with j hj
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

theorem norm_gaussFeature_mul_le {R x : ℝ} (hx : |x| ≤ R) (j : ℕ) (z : ℕ → ℝ) :
    ‖gaussFeature x j*z j‖ ≤ R^j / √(j.factorial:ℝ) * |z j| := by
  rw [Real.norm_eq_abs,abs_mul,gaussFeature,abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),
    abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)) (abs_nonneg _)
  exact (mul_le_of_le_one_left (by positivity)
    (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans
      (pow_le_pow_left₀ (abs_nonneg x) hx j)

theorem hasSum_gaussFeature_mul {z : ℕ → ℝ} (hz : z ∈ featurePaths) (x : ℝ) :
    HasSum (fun j => gaussFeature x j * z j) (featureDraw z x) :=
  (Summable.of_norm_bounded (summable_feature_majorant hz (abs_nonneg x))
    (fun j => norm_gaussFeature_mul_le le_rfl j z)).hasSum

theorem featureDraw_continuous {z : ℕ → ℝ} (hz : z ∈ featurePaths) :
    Continuous (featureDraw z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x|+1
  have hr : 0 ≤ R := by unfold R;positivity
  have he : ContinuousOn (featureDraw z) (Icc (-R) R) :=
    continuousOn_tsum (f := fun j y => gaussFeature y j*z j)
      (fun j => by unfold gaussFeature;fun_prop) (summable_feature_majorant hz hr)
      (fun j _ hy => norm_gaussFeature_mul_le (abs_le.mpr hy) j z)
  have hx : |x| < R := lt_add_one _
  exact he.continuousAt (Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2)

end NonparametricBayes
