/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ShiftMass
public import NonparametricBayes.Fractional.FractionalWeight
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # The exact fractional likelihood shift
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Assumption 2.1 and Theorem 2.2, PDF pp. 7–8. The center uses the sampling scale s. The fluctuation and path use u with u² = αs².
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def logModel (s : ℝ) (Z : H →ₗ[ℝ] ℝ) (x : H) :=
  -(s^2)*‖x‖^2/2 + s*Z x

def offset (t u : ℝ) (b x : H) := x-(t/u) • b

def combined (t u a e R R' : ℝ) := t*u*e+a*(R-R')

theorem add_logModel_eq {s u a : ℝ} (hs : 0 < s) (hu : 0 < u) (ha : u^2 = a*s^2)
    (Z : H →ₗ[ℝ] ℝ) (x b : H) (t e R R' l₀ : ℝ) :
    a*(l₀+logModel s Z x+R) + t*(u*(⟪x,b⟫+e-Z b/s)) =
      (‖b‖^2*t^2/2+combined t u a e R R') +
        a*(l₀+logModel s Z (offset t u b x)+R') := by
  have he : a = u^2/s^2 := (eq_div_iff (by positivity)).mpr ha.symm
  simp only [he,logModel,offset,combined,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,map_sub,map_smul,smul_eq_mul]
  field_simp
  ring

theorem powerWeight_eq_ofReal_exp (l a : ℝ) :
    powerWeight (ENNReal.ofReal (exp l)) a = ENNReal.ofReal (exp (a*l)) := by
  rw [powerWeight,ENNReal.toReal_ofReal (exp_pos _).le,← exp_mul,mul_comm l]

theorem powerWeight_mul_expo_eq {s u a : ℝ} (hs : 0 < s) (hu : 0 < u) (ha : u^2 = a*s^2)
    (Z : H →ₗ[ℝ] ℝ) (x b : H) (t e R R' l₀ : ℝ)
    {w g : ℝ≥0∞} {ψ θ : ℝ} (hf : ψ-θ = ⟪b,x⟫+e)
    (hw : w = ENNReal.ofReal (exp (l₀+logModel s Z x+R)))
    (hg : g = ENNReal.ofReal (exp (l₀+logModel s Z (offset t u b x)+R'))) :
    powerWeight w a * expo t (u*(ψ-(θ+Z b/s))) =
      ENNReal.ofReal (exp (‖b‖^2*t^2/2+combined t u a e R R'))*powerWeight g a := by
  rw [hw,hg,powerWeight_eq_ofReal_exp,powerWeight_eq_ofReal_exp,expo,
      ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,← sub_sub,hf,real_inner_comm x b,
    add_logModel_eq hs hu ha]

theorem effective_scale_eq {n a : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) :
    √(n*a)^2 = a*√n^2 := by
  rw [sq_sqrt (mul_nonneg hn ha),sq_sqrt hn,mul_comm]

end NonparametricBayes.FractionalPosterior
