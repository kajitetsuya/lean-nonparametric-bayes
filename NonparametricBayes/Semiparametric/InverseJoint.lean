/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.InverseTheorem
public import NonparametricBayes.Semiparametric.JointGaussian

/-! # Joint limits for several functionals in linear inverse problems
The posterior law of finitely many admissible functionals, centered at the efficient estimators and divided by the noise level, converges weakly in outer probability at a fixed truth, along any filter, to a centered normal law. The
covariance matrix is the Gram matrix of the images of the directions. A generalization of
`tendsto_inverse_normal`, which has one functional and the same source and conditions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace NonparametricBayes.InverseProblem

open WhiteNoise FractionalPosterior CredibleInterval LaplaceVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*} [Fintype J] [DecidableEq J]

/-- The covariance matrix of a family of directions. -/
def gram (A : E →L[ℝ] Coord) (h : J → E) : Matrix J J ℝ := Matrix.gram ℝ fun j => A (h j)

omit [Fintype J] [DecidableEq J] in
theorem gram_posSemidef [Finite J] (A : E →L[ℝ] Coord) (h : J → E) : (gram A h).PosSemidef := Matrix.posSemidef_gram ℝ _

omit [DecidableEq J] in
theorem dotProduct_mulVec_gram_eq (A : E →L[ℝ] Coord) (h : J → E) (t : J → ℝ) :
    t ⬝ᵥ (gram A h).mulVec t = ‖A (∑ j, t j • h j)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,map_sum]
  simp only [map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,dotProduct,Matrix.mulVec,gram,Matrix.gram_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [conj_trivial]
  rw [real_inner_comm (A (h i)) (A (h j))]
  ring

omit [DecidableEq J] in
theorem functional_sum (A : E →L[ℝ] Coord) (h : J → E) (t : J → ℝ) (x : E) :
    functional A (∑ j, t j • h j) x = ∑ j, t j*functional A (h j) x := by
  simp only [functional_apply,map_sum,map_smul,inner_sum,inner_smul_right,mul_neg,Finset.sum_neg_distrib]

omit [DecidableEq J] in
theorem coord_sum (A : E →L[ℝ] Coord) (h : J → E) (t : J → ℝ) (i : ℕ) :
    A (∑ j, t j • h j) i = ∑ j, t j*A (h j) i := by
  have := congrArg (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i) (map_sum A (fun j => t j • h j) Finset.univ)
  refine (this.trans (map_sum (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i) _ _)).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,map_smul]
  rfl

omit [DecidableEq J] in
theorem ae_linearSeries_eq_sum (A : E →L[ℝ] Coord) (h : J → E) (t : J → ℝ) :
    ∀ᵐ z ∂noise, linearSeries (A (∑ j, t j • h j)) z = ∑ j, t j*linearSeries (A (h j)) z := by
  have h₁ (j) := (noise_series (hasSum_sq (A (h j))).summable).1
  filter_upwards [ae_all_iff.mpr h₁] with z hz
  refine sumsTo.ordered_eq ?_
  have h₂ := tendsto_finsetSum Finset.univ fun j _ => (hz j).const_mul (t j)
  unfold sumsTo prefixSum at *
  convert h₂ using 2 with n
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {A : E →L[ℝ] Coord} {θ : E} {h : J → E} {μ : Measure E} [IsGaussian μ] {ι : Type*} {l : Filter ι} {e : ι → ℝ}

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ] [DecidableEq J] in
theorem Admissible.sum (ha : ∀ j, Admissible μ (h j)) (t : J → ℝ) : Admissible μ (∑ j, t j • h j) := by
  choose C hC using ha
  refine ⟨∑ j, |t j| * C j,fun M => ?_⟩
  rw [map_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j M) (abs_nonneg _)

/-- The scaled errors of a family of functionals. -/
def errors (A : E →L[ℝ] Coord) (h : J → E) (ε : ℝ) (y : ℕ → ℝ) (x : E) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => (functional A (h j) x-(-linearSeries (A (h j)) y))/ε

omit [SecondCountableTopology E] [CompleteSpace E] [DecidableEq J] in
theorem errors_measurable (ε : ℝ) (y : ℕ → ℝ) : Measurable (errors A h ε y) := by
  unfold errors
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => by fun_prop)

variable {R : ι → Kernel (ℕ → ℝ) E} [∀ i, IsMarkovKernel (R i)]

/-- The joint law of the scaled errors. -/
def jointLaw (P : Measure E) [IsProbabilityMeasure P] (A : E →L[ℝ] Coord) (h : J → E) (ε : ℝ) (y : ℕ → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨P.map (errors A h ε y),(Measure.isProbabilityMeasure_map_iff (errors_measurable ε y).aemeasurable).mpr inferInstance⟩

/-- Joint limit of the posterior law of the scaled errors of finitely many functionals, in outer probability. -/
theorem joint_functional_bernstein_von_mises (hc : (∫ x, x ∂μ) = 0) (ha : ∀ j, Admissible μ (h j))
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => jointLaw (R q.1 q.2) A h (e q.1) q.2)
      (outerLimit l fun i => response A (e i) θ) (𝓝 (gaussianLaw (gram A h))) := by
  refine tendsto_joint_normal (gram_posSemidef A h) fun t => ?_
  rw [dotProduct_mulVec_gram_eq]
  refine (tendsto_inverse_normal hc (Admissible.sum ha t) he hb hR).congr' ?_
  have hs : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response A (e i) θ,
      linearSeries (A (∑ j, t j • h j)) q.2 = ∑ j, t j*linearSeries (A (h j)) q.2 := by
    refine eventually_outerLimit (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
    have hall : ∀ᵐ z ∂noise, ∀ k : Option J, -linearSeries (A (k.elim (∑ j, t j • h j) h)) (observe A (e i) θ z) =
        estimator A θ (e i) (k.elim (∑ j, t j • h j) h) z :=
          ae_all_iff.mpr fun k => ae_neg_linearSeries_eq_estimator A θ (e i) _
    refine ((observeEquiv A θ (ne_of_gt hi)).measurableEmbedding.ae_map_iff).mpr ?_
    filter_upwards [hall,ae_linearSeries_eq_sum A h t] with z hz hz'
    have h₁ := hz none
    have h₂ (j) := hz (some j)
    simp only [Option.elim] at h₁ h₂
    change linearSeries _ (observe A (e i) θ z) = ∑ j, t j*linearSeries _ (observe A (e i) θ z)
    rw [neg_eq_iff_eq_neg.mp h₁]
    simp_rw [fun j => neg_eq_iff_eq_neg.mp (h₂ j)]
    simp only [estimator,functional_sum,hz',Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  filter_upwards [hs] with q hq
  refine Subtype.ext ?_
  change (R q.1 q.2).map _ = ((R q.1 q.2).map _).map _
  rw [Measure.map_map (measurable_inner_left t) (errors_measurable _ _)]
  congr 1
  funext x
  simp only [errors,Function.comp_apply,hq,PiLp.inner_apply,functional_sum]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end NonparametricBayes.InverseProblem
