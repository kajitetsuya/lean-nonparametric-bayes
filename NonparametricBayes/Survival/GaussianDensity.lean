/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Gaussian densities on a finite-dimensional inner product space
The law with the density proportional to exp(-⟨h,I h⟩/2), for a positive definite operator I, is the image of the standard Gaussian law under a linear map T with ⟨T v,I (T w)⟩ = ⟨v,w⟩. The covariance operator TT* is the inverse of I. These facts identify the limit in parametric Bernstein–von Mises theorems.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal
namespace NonparametricBayes.GaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Density
variable [MeasurableSpace E] [BorelSpace E]

theorem integrable_square : Integrable fun x : E => Real.exp (-(1/2 : ℝ)*‖x‖^2) := by
  by_contra h
  have h₁ := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1/2) (by norm_num)
  rw [integral_undef h] at h₁
  exact (Real.rpow_pos_of_pos (by positivity) _).ne h₁

variable (E) in
/-- The norming constant of the standard Gaussian density. -/
def constant : ℝ := ∫ x : E, Real.exp (-(1/2 : ℝ)*‖x‖^2)

theorem constant_pos : 0 < constant E := by
  rw [constant,GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  positivity

variable (E) in
/-- The density of the standard Gaussian law. -/
theorem stdGaussian_eq_withDensity_volume : stdGaussian E = volume.withDensity fun x :
    E => ENNReal.ofReal (Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E) := by
  have hN := constant_pos (E := E)
  have hf : Measurable fun x : E => Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E := by fun_prop
  have hi : Integrable fun x : E => Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E := integrable_square.div_const _
  have : IsFiniteMeasure (volume.withDensity fun x : E => ENNReal.ofReal (Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E)) := isFiniteMeasure_withDensity_ofReal hi.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian,charFun_apply,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e₁ (x : E) : (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E)).toReal • Complex.exp ((inner ℝ x t : ℝ)*Complex.I) = (constant E : ℂ)⁻¹*Complex.exp (-(1/2 : ℂ)*(‖x‖ : ℂ)^2+Complex.I*(inner ℝ t x : ℝ)) := by
    rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul,Complex.exp_add,real_inner_comm t x,mul_comm Complex.I]
    push_cast
    ring
  have h₁ := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1/2 : ℂ)) (by norm_num) Complex.I t
  have h₂ : (constant E : ℂ) = (Real.pi/(1/2 : ℂ))^(finrank ℝ E/2 : ℂ) := by
    rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm (V := E) (b := (1/2 : ℂ)) (by norm_num),constant,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    push_cast
    rfl
  simp only [e₁]
  rw [integral_const_mul,h₁,← h₂,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),one_mul,Complex.I_sq]
  congr 1
  ring

theorem standard_integral (φ : E → ℝ) : ∫ x, φ x ∂stdGaussian E = (∫ x, φ x*Real.exp (-(1/2 : ℝ)*‖x‖^2))/constant E := by
  have hf : Measurable fun x : E => Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E := by fun_prop
  have hN := constant_pos (E := E)
  rw [stdGaussian_eq_withDensity_volume E,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E)).toReal • φ x = φ x*Real.exp (-(1/2 : ℝ)*‖x‖^2)/constant E
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

end Density

/-- A linear isomorphism that transforms the quadratic form of I into the squared norm. -/
def Root (I : E →L[ℝ] E) (T : E ≃L[ℝ] E) : Prop := ∀ v w, inner ℝ (T v) (I (T w)) = inner ℝ v w

theorem exists_root {I : E →L[ℝ] E} (hs : (I : E →ₗ[ℝ] E).IsSymmetric) (hp : ∀ v, v ≠ 0 → 0 < inner ℝ v (I v)) : ∃ T, Root I T := by
  let b := hs.eigenvectorBasis rfl
  let c := hs.eigenvalues rfl
  have hb (i : Fin (finrank ℝ E)) : I (b i) = c i • b i := hs.apply_eigenvectorBasis rfl i
  have hc (i : Fin (finrank ℝ E)) : 0 < c i := by
    have h₁ := hp (b i) (b.orthonormal.ne_zero i)
    rw [hb,inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one] at h₁
    exact h₁
  let S : E →ₗ[ℝ] E := ∑ i, (√(c i))⁻¹ • ((innerSL ℝ (b i)).toLinearMap.smulRight (b i))
  have hS (v : E) : S v = ∑ i, ((√(c i))⁻¹*inner ℝ (b i) v) • b i := by
    simp only [S,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_smul]
    rfl
  have h₂ (v w : E) : inner ℝ (S v) (I (S w)) = inner ℝ v w := by
    have e₁ : I (S w) = ∑ i, (c i*((√(c i))⁻¹*inner ℝ (b i) w)) • b i := by
      rw [hS,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,hb,smul_smul,mul_comm]
    rw [e₁,hS,b.orthonormal.inner_sum,← b.sum_inner_mul_inner v w]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₃ : √(c i) ≠ 0 := (Real.sqrt_pos.mpr (hc i)).ne'
    have h₄ : c i = √(c i)*√(c i) := (Real.mul_self_sqrt (hc i).le).symm
    rw [real_inner_comm (b i) v]
    change (√(c i))⁻¹*inner ℝ (b i) v*(c i*((√(c i))⁻¹*inner ℝ (b i) w)) = _
    generalize (inner ℝ (b i) v : ℝ) = x
    generalize (inner ℝ (b i) w : ℝ) = y
    calc _ = (√(c i))⁻¹*x*(√(c i)*√(c i)*((√(c i))⁻¹*y)) := by rw [← h₄]
      _ = _ := by field_simp
  have h₅ : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun v hv => by
    have := h₂ v v
    rw [hv,inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo S h₅).toContinuousLinearEquiv,h₂⟩

variable {I : E →L[ℝ] E} {T : E ≃L[ℝ] E}

/-- The covariance operator is the inverse of I. -/
theorem Root.adjoint_toContinuousLinearMap_eq (h : Root I T) (y : E) :
    I (T (ContinuousLinearMap.adjoint (T : E →L[ℝ] E) y)) = y := by
  refine ext_inner_left ℝ fun v => ?_
  obtain ⟨u,rfl⟩ := T.surjective v
  rw [h]
  exact ContinuousLinearMap.adjoint_inner_right (T : E →L[ℝ] E) u y

theorem Root.covariance_eq (h : Root I T) (hi : Function.Injective I) {A : E → E}
    (hA : ∀ y, I (A y) = y) (u v : E) :
    inner ℝ (ContinuousLinearMap.adjoint (T : E →L[ℝ] E) u) (ContinuousLinearMap.adjoint (T : E →L[ℝ] E) v) = inner ℝ u (A v) := by
  rw [hi ((hA v).trans (h.adjoint_toContinuousLinearMap_eq v).symm)]
  exact ContinuousLinearMap.adjoint_inner_left (T : E →L[ℝ] E) _ _

/-- Averages with the weight exp(-⟨h,I h⟩/2) are averages under the image of the standard Gaussian law. -/
theorem Root.average_root_eq [MeasurableSpace E] [BorelSpace E] (h : Root I T) (φ : E → ℝ) :
    (∫ v, φ v*Real.exp (-(inner ℝ v (I v)/2)))/(∫ v, Real.exp (-(inner ℝ v (I v)/2))) = ∫ v, φ v ∂(stdGaussian E).map T := by
  have hd : LinearMap.det (T.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  have h₁ := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hd
  have hT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  obtain ⟨c,hc,h₂⟩ : ∃ c : ℝ, 0 < c ∧ ∀ F : E → ℝ, ∫ x, F (T x) = c*∫ v, F v := by
    refine ⟨|(LinearMap.det (T.toLinearEquiv : E →ₗ[ℝ] E))⁻¹|,abs_pos.mpr (inv_ne_zero hd),fun F => ?_⟩
    have h₃ : (volume : Measure E).map T = ENNReal.ofReal |(LinearMap.det (T.toLinearEquiv : E →ₗ[ℝ] E))⁻¹| • volume := h₁
    rw [← hT.integral_map,h₃,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  have e₁ (x : E) : Real.exp (-(inner ℝ (T x) (I (T x))/2)) = Real.exp (-(1/2 : ℝ)*‖x‖^2) := by
    rw [h,real_inner_self_eq_norm_sq]
    congr 1
    ring
  rw [hT.integral_map,standard_integral,constant,← mul_div_mul_left _ _ hc.ne',← h₂,← h₂]
  simp only [e₁]

end NonparametricBayes.GaussianDensity
end
