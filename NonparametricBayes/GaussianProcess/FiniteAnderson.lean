/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RotationImprovement
public import NonparametricBayes.GaussianProcess.CompressionBound
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Anderson comparison for finite-dimensional Gaussian laws
GV (2017), Proposition 11.19, p. 319 and Lemma K.12.
A positive covariance operator is a sum of positive rank-one
operators. Its vectors give a standard-normal representation
without a nonsingularity assumption.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Complex InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

attribute [local instance] isProbabilityMeasure_standardRows

def linearDraw {J : Type*} [Fintype J] (u : J → E) (x : J → ℝ) :=
  ∑ i, x i • u i

theorem measurable_linearDraw {J : Type*} [Fintype J] (u : J → E) :
    Measurable (linearDraw u) := by
  unfold linearDraw
  fun_prop

theorem charFun_map_linearDraw_eq_exp {J : Type*} [Fintype J] (u : J → E) (t : E) :
    charFun ((standardRows J).map (linearDraw u)) t =
      exp (-((↑(∑ i, ⟪u i,t⟫^2) : ℂ)/2)) := by
  rw [charFun_apply,integral_map (measurable_linearDraw u).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  unfold standardRows normalProduct linearDraw
  simp_rw [sum_inner,ofReal_sum,Finset.sum_mul,exp_sum,
    integral_fintype_prod_eq_prod (f := fun i x => exp (⟪x • u i,t⟫ * I)),
    real_inner_smul_left,mul_comm _ (⟪_,_⟫),ofReal_mul,← charFun_apply_real,
    charFun_gaussianReal]
  simp only [ofReal_zero,mul_zero,zero_mul,NNReal.coe_one,ofReal_one,one_mul,zero_sub]
  simp_rw [← exp_sum,Finset.sum_neg_distrib,← Finset.sum_div,← ofReal_pow]

theorem shiftComparison_map_linearDraw {J : Type*} [Fintype J] (u : J → E) :
    ShiftComparison ((standardRows J).map (linearDraw u)) (Fintype.card J*Real.log 2+1) := by
  intro S hs hv hn w
  have hm := measurable_linearDraw u
  have ht : MeasurableSet (shiftPreimage S w) := (measurable_id.sub measurable_const) hs.measurableSet
  rw [Measure.map_apply hm ht,Measure.map_apply hm hs.measurableSet]
  apply measure_standardRows_le (hm hs.measurableSet)
  intro x hx y hy
  have he : linearDraw u (compressPoint y x) =
      (1/2:ℝ) • (linearDraw u x-w)+(1/2:ℝ) • -(linearDraw u y-w) := by
    rw [smul_neg,← sub_eq_add_neg,← smul_sub,sub_sub_sub_cancel_right]
    unfold linearDraw compressPoint
    rw [← Finset.sum_sub_distrib,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← sub_smul,smul_smul,show (x i-y i)/2 = 1/2*(x i-y i) by ring]
  change linearDraw u (compressPoint y x) ∈ S
  rw [he]
  exact hv (show linearDraw u x-w ∈ S from hx) (hn _ hy)
    (by norm_num) (by norm_num) (by norm_num)

variable [FiniteDimensional ℝ E] {μ : Measure E} [IsGaussian μ]

theorem exists_eq_map_linearDraw (hc : (∫ x, x ∂μ) = 0) :
    ∃ (m : ℕ) (u : Fin m → E), μ = (standardRows (Fin m)).map (linearDraw u) := by
  let := FiniteDimensional.completeSpace ℝ E
  have hp := (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
    (isPositive_covarianceOperator (μ := μ))
  obtain ⟨m,u,hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hp
  refine ⟨m,u,Measure.ext_of_charFun ?_⟩
  funext t
  have he : covarianceBilin μ t t = ∑ i, ⟪u i,t⟫^2 := by
    have hi := covarianceOperator_inner (μ := μ) IsGaussian.memLp_two_id t t
    rw [hu] at hi
    rw [covarianceBilin_apply IsGaussian.memLp_two_id,show (∫ x, id x ∂μ) = 0 from hc]
    simp only [sub_zero,← hi,_root_.sum_apply,rankOne_apply,sum_inner,real_inner_smul_left,sq]
  rw [charFun_map_linearDraw_eq_exp,IsGaussian.charFun_eq',show (∫ x, id x ∂μ) = 0 from hc,he]
  simp

theorem shiftComparison_anderson (hc : (∫ x, x ∂μ) = 0) : ShiftComparison μ 0 := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨m,u,hu⟩ := exists_eq_map_linearDraw hc
  have ht : ShiftComparison μ (Fintype.card (Fin m)*Real.log 2+1) := by
    rw [hu]
    exact shiftComparison_map_linearDraw u
  exact ht.sharp hc

end NonparametricBayes
