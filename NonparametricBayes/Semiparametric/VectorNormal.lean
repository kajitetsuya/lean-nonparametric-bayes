/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorGaussian

/-! # The limit law for a vector parameter as a multivariate normal law
For an information matrix `M`, the limit law in `VectorGaussian` is the normal law with mean `θ + s⁻¹ M⁻¹ G` and covariance matrix `(s² M)⁻¹`, in the notation of Mathlib. In dimension one it is the limit law of `LocalGaussian`. These are vector versions of the corrected limit law in GV (2017), Theorems 12.8–9, pp. 371–376. The printed center, for a real functional, omits the factor `s⁻¹`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function of the limit law. -/
theorem charFun_target_eq_exp (θ : E) (s : ℝ) (I : Information E) (G x : E) :
    charFun (target θ s I G) x = Complex.exp (inner ℝ x (θ+s⁻¹ • I.root (I.dual G))*Complex.I-(‖s⁻¹ • I.dual x‖^2 : ℝ)/2) := by
  have hm : Measurable (chart θ s I G) := (chart_measurable θ s I).comp measurable_prodMk_left
  have e (z : E) : inner ℝ (chart θ s I G z) x = inner ℝ x (θ+s⁻¹ • I.root (I.dual G))+inner ℝ z (s⁻¹ • I.dual x) := by
    rw [chart,map_add,smul_add,← add_assoc,inner_add_left,real_inner_comm x,inner_smul_left,
        inner_smul_right,root_score_eq]
    rfl
  rw [target,charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [e]
  have h := charFun_stdGaussian (s⁻¹ • I.dual x)
  rw [charFun_apply] at h
  push_cast at h ⊢
  simp_rw [add_mul,Complex.exp_add]
  rw [integral_const_mul,h,← Complex.exp_add]
  congr 1
  ring

end General

section Matrix
variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}

/-- A positive definite matrix as an information operator. -/
def ofMatrix (hM : M.PosDef) : Information (EuclideanSpace ℝ ι) where
  map := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  symmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  positive v hv := by
    rw [Matrix.inner_toEuclideanCLM]
    have h := hM.dotProduct_mulVec_pos (x := v.ofLp) (fun h => hv (WithLp.ofLp_injective 2 h))
    simpa using h

theorem root_dual_eq_toEuclideanCLM_inv (hM : M.PosDef) (G : EuclideanSpace ℝ ι) :
    (ofMatrix hM).root ((ofMatrix hM).dual G) = Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ G := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) M ((ofMatrix hM).root ((ofMatrix hM).dual G))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ G := congrArg _ (map_root_dual_eq (ofMatrix hM) G)
  rw [← h,← mul_apply_eq_comp,← map_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),map_one]
  rfl

theorem sq_norm_dual_eq_dotProduct_ofLp (hM : M.PosDef) (x : EuclideanSpace ℝ ι) (r : ℝ) :
    ‖r • (ofMatrix hM).dual x‖^2 = x.ofLp ⬝ᵥ (r^2 • M⁻¹).mulVec x.ofLp := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq,← root_score_eq,
      root_dual_eq_toEuclideanCLM_inv,
    real_inner_comm,Matrix.inner_toEuclideanCLM,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

/-- The limit law is a multivariate normal law. -/
theorem target_eq_multivariateGaussian (hM : M.PosDef) (θ G : EuclideanSpace ℝ ι) (s : ℝ) :
    target θ s (ofMatrix hM) G = multivariateGaussian (θ+s⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ G) ((s⁻¹)^2 • M⁻¹) := by
  have hS : ((s⁻¹)^2 • M⁻¹).PosSemidef := hM.inv.posSemidef.smul (sq_nonneg _)
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_multivariateGaussian hS,charFun_target_eq_exp,root_dual_eq_toEuclideanCLM_inv,
      ← sq_norm_dual_eq_dotProduct_ofLp hM]

end Matrix

section Scalar

/-- A positive number as an information operator on the line. -/
def ofReal {J : ℝ} (hJ : 0 < J) : Information ℝ where
  map := J • ContinuousLinearMap.id ℝ ℝ
  symmetric x y := by simp; ring
  positive v hv := by
    have h : 0 < v^2 := by positivity
    simp only [smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,RCLike.inner_apply,conj_trivial]
    nlinarith [mul_pos hJ h]

/-- In dimension one the limit law is the limit law of the scalar theorems. -/
theorem target_scalar_eq {J s : ℝ} (hJ : 0 < J) (hs : 0 < s) (θ G : ℝ) : target θ s (ofReal hJ) G =
    LocalAsymptoticNormality.target θ s J G := by
  obtain ⟨C,hC,h⟩ := exists_target_eq_withDensity_volume hs θ (ofReal hJ) G
  have hq (t : ℝ) : quadratic θ s (ofReal hJ) G t = LocalAsymptoticNormality.quadratic θ s J G t := by
    simp only [quadratic,LocalAsymptoticNormality.quadratic,ofReal,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,RCLike.inner_apply,conj_trivial]
    ring
  let ν := (volume : Measure ℝ).withDensity fun t => tilt (LocalAsymptoticNormality.quadratic θ s J G t)
  have hm : Measurable fun t => tilt (LocalAsymptoticNormality.quadratic θ s J G t) := by unfold tilt LocalAsymptoticNormality.quadratic; fun_prop
  have h₁ : target θ s (ofReal hJ) G = ENNReal.ofReal C • ν := by
    rw [h]
    simp_rw [hq]
    exact withDensity_smul _ hm
  have h₂ : LocalAsymptoticNormality.target θ s J G = ENNReal.ofReal (factor s J G) • ν := by
    rw [LocalAsymptoticNormality.target,gaussianReal_of_var_ne_zero _ (var_pos hs hJ).ne',← withDensity_smul _ hm]
    exact congrArg _ (funext fun t => gaussianPDF_location_eq hs hJ θ G t)
  have h₃ : ENNReal.ofReal C*ν univ = 1 := by rw [← smul_eq_mul,← smul_apply,← h₁,measure_univ]
  have h₄ : ENNReal.ofReal (factor s J G)*ν univ = 1 := by rw [← smul_eq_mul,← smul_apply,← h₂,measure_univ]
  rw [h₁,h₂,ENNReal.eq_inv_of_mul_eq_one_left h₃,ENNReal.eq_inv_of_mul_eq_one_left h₄]

end Scalar

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
