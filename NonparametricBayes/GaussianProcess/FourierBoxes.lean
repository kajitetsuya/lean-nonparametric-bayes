/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FiniteAnderson
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Small box probabilities from a characteristic function bound
GV (2017), Theorem 11.57, p. 345, conditions (11.21)–(11.22).
Smooth the characteristic function with independent standard normals.
No joint density or nonsingular Gaussian hypothesis is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_standardRows

theorem normal_damping_le {r : ℝ} (hr : 0 < r) :
    (∫ z, exp (-((z/r)^2)/4) ∂gaussianReal 0 1) ≤ 2*r := by
  let b := 1/2+1/(4*r^2)
  have hb : 0 < b := by unfold b; positivity
  have hf (z : ℝ) : gaussianPDFReal 0 1 z • exp (-((z/r)^2)/4) =
      (√(2*π))⁻¹ * exp (-b*z^2) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,
      sub_zero,mul_assoc,← exp_add]
    congr 2
    unfold b
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [hf]
  rw [integral_const_mul,integral_gaussian,← div_eq_inv_mul,
    ← sqrt_div (by positivity)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),div_le_iff₀ hb]
  have he : (2*r)^2*(2*π)*b = 4*π*r^2+2*π := by unfold b;field_simp;ring
  linarith [pi_pos,show 0 ≤ π*r^2 by positivity]

variable {J : Type*} [Fintype J]

def boxPhase (t x : J → ℝ) : ℂ :=
  Complex.exp ((↑(∑ i, t i*x i) : ℂ)*Complex.I)

theorem boxPhase_norm (t x : J → ℝ) : ‖boxPhase t x‖ = 1 := by
  simp [boxPhase,Complex.norm_exp]

theorem integral_standardRows_eq (t : J → ℝ) :
    (∫ x, boxPhase t x ∂standardRows J) = (↑(exp (-rowEnergy t/2)) : ℂ) := by
  have h := charFun_map_linearDraw_eq_exp t (1:ℝ)
  rw [charFun_apply_real,integral_map (measurable_linearDraw t).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))] at h
  simpa [boxPhase,rowEnergy,linearDraw,smul_eq_mul,Real.inner_apply,
    Complex.ofReal_exp,mul_comm,neg_div] using h

theorem boxPhase_shift_eq (t y x : J → ℝ) (r : ℝ) :
    boxPhase (fun i => (x i-y i)/r) t =
      boxPhase (fun i => t i/r) x * boxPhase (fun i => -(t i/r)) y := by
  unfold boxPhase
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,← Finset.sum_add_distrib]
  have he (i) : (x i-y i)/r*t i = t i/r*x i + -(t i/r)*y i := by ring
  simp_rw [he]

theorem gaussian_box_integral_le {Q : Measure (J → ℝ)} [IsProbabilityMeasure Q]
    (h : ∀ t : J → ℝ, ‖∫ x, boxPhase t x ∂Q‖ ≤ exp (-rowEnergy t/4))
    (y : J → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, exp (-rowEnergy (fun i => (x i-y i)/r)/2) ∂Q) ≤ (2*r)^Fintype.card J := by
  let f := fun x t : J → ℝ => boxPhase (fun i => (x i-y i)/r) t
  have hi : Integrable (Function.uncurry f) (Q.prod (standardRows J)) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · unfold f Function.uncurry boxPhase
      fun_prop
    exact ae_of_all _ fun p => (boxPhase_norm _ _).le
  have hu (t : J → ℝ) : ‖∫ x, f x t ∂Q‖ ≤ ∏ i, exp (-((t i/r)^2)/4) := by
    unfold f
    simp_rw [boxPhase_shift_eq]
    rw [integral_mul_const,norm_mul,boxPhase_norm,mul_one,← Real.exp_sum,
      ← Finset.sum_div,Finset.sum_neg_distrib]
    exact h _
  have he : (↑(∫ x, exp (-rowEnergy (fun i => (x i-y i)/r)/2) ∂Q) : ℂ) =
      ∫ t, ∫ x, f x t ∂Q ∂standardRows J := by
    rw [← integral_complex_ofReal,← integral_integral_swap hi]
    exact integral_congr_ae (ae_of_all _ fun x => (integral_standardRows_eq _).symm)
  have hz := norm_integral_le_integral_norm (μ := standardRows J) (fun t => ∫ x, f x t ∂Q)
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at hz
  refine ((le_abs_self _).trans hz).trans ?_
  have hp : Integrable (fun t : J → ℝ => ∏ i, exp (-((t i/r)^2)/4)) (standardRows J) := by
    refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),← exp_sum,exp_le_one_iff]
    exact Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  refine (integral_mono hi.integral_prod_right.norm hp hu).trans ?_
  rw [standardRows,normalProduct,integral_fintype_prod_eq_prod
    (f := fun _ z => exp (-((z/r)^2)/4)),Finset.prod_const,Finset.card_univ]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) (normal_damping_le hr) _

end NonparametricBayes
