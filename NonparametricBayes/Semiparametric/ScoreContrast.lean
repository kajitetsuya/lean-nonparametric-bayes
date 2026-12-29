/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SliceInputs
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Signed LAN contrasts and the no-bias term
GV (2017), Equations (12.10)–(12.12), pp. 373–374. The inner-product contribution is subtracted once. Both remainder bounds are absolute.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def full (s : ℝ) (Z : E →ₗ[ℝ] ℝ) (r : E → ℝ) (x : E) :=
  s*Z x - s^2*‖x‖^2/2 + r x

def drift (s d : ℝ) (x b : E) := s^2 * ⟪x-d • b,d • b⟫

theorem full_sub_full_eq_quadratic (θ t s : ℝ) (Z : E →ₗ[ℝ] ℝ) (r : E → ℝ) (x b : E) :
    full s Z r x - full s Z r (x-(t-θ) • b) =
      quadratic θ s (‖b‖^2) (Z b) t +
      (r x - r (x-(t-θ) • b) - drift s (t-θ) x b) := by
  simp only [full,drift,quadratic,map_sub,map_smul,smul_eq_mul,norm_sub_sq_real,
    inner_sub_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem drift_eq_zero {d : ℝ} {x b : E} (h : ⟪x-d • b,b⟫ = 0) (s : ℝ) :
    drift s d x b = 0 := by
  rw [drift,real_inner_smul_right,h,mul_zero,mul_zero]

theorem drift_eq {d : ℝ} {x b₀ : E} (h : ⟪x-d • b₀,b₀⟫ = 0) (s : ℝ) (b : E) :
    drift s d x b = s^2*d*⟪x,b-b₀⟫ - (s*d)^2*(‖b‖^2-‖b₀‖^2) := by
  have he : ⟪x,b₀⟫ = d*‖b₀‖^2 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  rw [drift,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,inner_sub_right,he]
  ring

theorem abs_drift_le {s d : ℝ} (hs : 0 ≤ s) {x b₀ : E} (h : ⟪x-d • b₀,b₀⟫ = 0)
    (b : E) :
    |drift s d x b| ≤
      (s*‖x‖*‖b-b₀‖/2+|‖b‖^2-‖b₀‖^2|)*(1+(s*d)^2) := by
  rw [drift_eq h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s),abs_mul,abs_of_nonneg (sq_nonneg (s*d)),add_mul]
  refine add_le_add ?_ ?_
  · have ht : |s*d| ≤ (1+(s*d)^2)/2 := by
      nlinarith [sq_nonneg (|s*d|-1),sq_abs (s*d)]
    rw [abs_mul,abs_of_nonneg hs] at ht
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ s*‖x‖*‖b-b₀‖ by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (b-b₀))
      (show 0 ≤ s^2*|d| by positivity)]
  nlinarith [abs_nonneg (‖b‖^2-‖b₀‖^2)]

theorem abs_full_le {θ t s a b : ℝ} {r : E → ℝ} {x v : E}
    (hr : |r x-r (x-(t-θ) • v)| ≤ a*weight θ s t)
    (hd : |drift s (t-θ) x v| ≤ b*weight θ s t) (Z : E →ₗ[ℝ] ℝ) :
    |full s Z r x-full s Z r (x-(t-θ) • v)-quadratic θ s (‖v‖^2) (Z v) t| ≤
      (a+b)*weight θ s t := by
  rw [full_sub_full_eq_quadratic,add_sub_cancel_left,add_mul]
  exact (abs_sub _ _).trans (add_le_add hr hd)

end NonparametricBayes.LocalAsymptoticNormality
