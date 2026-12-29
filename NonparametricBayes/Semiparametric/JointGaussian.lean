/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CramerWold
public import NonparametricBayes.Semiparametric.LocalizedWeak
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Joint normal limits from linear combinations
A family of random vectors has a centered normal limit if every linear combination of the coordinates has the normal limit
with the corresponding variance. The index is any type with a filter. This turns limits of single functionals, which hold for
every linear combination, into joint limits. The device is due to Cramér and Wold, J. London Math. Soc. 11 (1936), pp. 290–294.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace NonparametricBayes.LaplaceVector

open FractionalPosterior

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The centered normal law with a given covariance matrix, which has to be positive semidefinite. For any other matrix it is the point mass at zero. -/
def gaussianLaw (S : Matrix J J ℝ) : ProbabilityMeasure (EuclideanSpace ℝ J) := ⟨multivariateGaussian 0 S,inferInstance⟩

/-- A linear combination of the coordinates of a centered normal vector. -/
theorem projected_eq_centered {S : Matrix J J ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ J) :
    projected (gaussianLaw S) t = centered (t.ofLp ⬝ᵥ S.mulVec t.ofLp).toNNReal := by
  refine Subtype.ext
      (@measure_dense_eq ℝ _ _ _ _ _ _ _ (projected _ t).2 (centered _).2 _ dense_univ fun u _ =>
        ?_)
  change charFun ((multivariateGaussian 0 S).map fun x => inner ℝ t x) u = charFun (gaussianReal 0 _) u
  have h₁ : charFun ((multivariateGaussian 0 S).map fun x => inner ℝ t x) u = charFun (multivariateGaussian 0 S) (u • t) := by
    rw [charFun_apply,charFun_apply,integral_map (measurable_inner_left t).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_smul_right,real_inner_comm]
    simp [mul_comm]
  have h₂ : 0 ≤ t.ofLp ⬝ᵥ S.mulVec t.ofLp := by simpa using hS.dotProduct_mulVec_nonneg t.ofLp
  rw [h₁,charFun_multivariateGaussian hS,charFun_gaussianReal,Real.coe_toNNReal _ h₂]
  congr 1
  simp [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct]
  ring

/-- Joint normality along any filter follows from the normal limits of all linear combinations. -/
theorem tendsto_joint_normal {A : Type*} {l : Filter A}
    {P : A → ProbabilityMeasure (EuclideanSpace ℝ J)} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    (h : ∀ t : EuclideanSpace ℝ J, Tendsto (fun i => projected (P i) t) l (𝓝 (centered (t.ofLp ⬝ᵥ S.mulVec t.ofLp).toNNReal))) :
    Tendsto P l (𝓝 (gaussianLaw S)) :=
  tendsto_weak_of_projected fun t => by rw [projected_eq_centered hS t]; exact h t

variable {X : Type*} [MeasurableSpace X]

omit [DecidableEq J] in
theorem measurable_family {f : J → X → ℝ} (hf : ∀ j, Measurable (f j)) : Measurable fun x => (WithLp.toLp 2 fun j => f j x : EuclideanSpace ℝ J) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hf)

/-- The joint law of a finite family of measurable functions. -/
def familyLaw (P : Measure X) [IsProbabilityMeasure P] {f : J → X → ℝ} (hf : ∀ j, Measurable (f j)) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨P.map fun x => WithLp.toLp 2 fun j => f j x,(Measure.isProbabilityMeasure_map_iff (measurable_family hf).aemeasurable).mpr inferInstance⟩

omit [DecidableEq J] in
/-- A linear combination of the coordinates has the law of the linear combination of the functions. -/
theorem projected_eq_law (P : Measure X) [IsProbabilityMeasure P] {f : J → X → ℝ}
    (hf : ∀ j, Measurable (f j)) (t : EuclideanSpace ℝ J)
    {g : X → ℝ} (hg : Measurable g) (h : ∀ᵐ x ∂P, g x = ∑ j, t j*f j x) : projected (familyLaw P hf) t = law P hg := by
  refine Subtype.ext ?_
  change (P.map _).map _ = P.map _
  rw [Measure.map_map (measurable_inner_left t) (measurable_family hf)]
  refine Measure.map_congr ?_
  filter_upwards [h] with x hx
  simp only [hx,Function.comp_apply,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The matrix of second moments of a finite family. -/
def moments (P : Measure X) (f : J → X → ℝ) : Matrix J J ℝ := Matrix.of fun i j => ∫ x, f i x*f j x ∂P

omit [DecidableEq J] in
theorem dotProduct_mulVec_moments_eq {P : Measure X} {f : J → X → ℝ} (hf : ∀ j, MemLp (f j) 2 P)
    (t : J → ℝ) :
    t ⬝ᵥ (moments P f).mulVec t = ∫ x, (∑ j, t j*f j x)^2 ∂P := by
  have h (i j) : Integrable (fun x => t i*f i x*(t j*f j x)) P := ((hf i).const_mul (t i)).integrable_mul ((hf j).const_mul (t j))
  simp_rw [sq,Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  simp only [dotProduct,Matrix.mulVec,moments,Matrix.of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,mul_right_comm,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)

omit [DecidableEq J] in
theorem moments_posSemidef {P : Measure X} {f : J → X → ℝ} (hf : ∀ j, MemLp (f j) 2 P) : (moments P f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.ext fun i j => ?_) fun t => ?_
  · simp [moments,Matrix.conjTranspose_apply,mul_comm]
  · rw [star_trivial,dotProduct_mulVec_moments_eq hf]
    exact integral_nonneg fun _ => sq_nonneg _

end NonparametricBayes.LaplaceVector
