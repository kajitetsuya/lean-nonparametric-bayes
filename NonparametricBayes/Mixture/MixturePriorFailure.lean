/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PowerLogRate
public import NonparametricBayes.Mixture.BroadTruth
public import NonparametricBayes.Mixture.LaplaceTruth
public import NonparametricBayes.Mixture.VariancePrior
public import NonparametricBayes.Dirichlet.Sethuraman

/-! # Failure of both prior-mass assertions for a thin base
GV (2017), Proposition 9.14, pp. 246–248, under the hypotheses
on pp. 240–241. The same independent prior works in both branches.
The upper bound applies to outer mass, even for the KL-only ball.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes
open Hellinger

attribute [local instance] thinBase_finite variancePrior_probability
  broadGaussian_probability laplaceTruth_probability

theorem thinBase_ne_zero : thinBase univ ≠ 0 :=
  (ENNReal.toReal_pos_iff.mp thinBase_pos).1.ne'

def thinDirichlet : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
  (existsUnique_dirichletProcess thinBase thinBase_ne_zero).exists.choose

theorem thinDirichlet_law : IsDirichletProcess thinBase (thinDirichlet : Measure _) :=
  (existsUnique_dirichletProcess thinBase thinBase_ne_zero).exists.choose_spec

/-- The product of the Dirichlet process prior with thin base and the law of the inverse of a
standard exponential precision. -/
def thinProduct := (thinDirichlet : Measure (ProbabilityMeasure ℝ)).prod variancePrior

theorem thinProduct_probability : IsProbabilityMeasure thinProduct := by
  unfold thinProduct
  infer_instance

def positiveVariance (x : ℝ) : ℝ≥0 := if 0 < x then x.toNNReal else 1

theorem measurable_positiveVariance : Measurable positiveVariance := by
  unfold positiveVariance
  exact Measurable.ite measurableSet_Ioi measurable_id'.real_toNNReal measurable_const

theorem positiveVariance_pos (x : ℝ) : 0 < positiveVariance x := by
  unfold positiveVariance
  split
  · exact Real.toNNReal_pos.mpr ‹0 < x›
  · exact zero_lt_one

theorem positiveVariance_ae :
    (fun x => (positiveVariance x : ℝ)) =ᵐ[variancePrior] id := by
  filter_upwards [variancePrior_positive] with x hx
  rw [positiveVariance,ite_eq_left hx,Real.coe_toNNReal _ hx.le]
  rfl

def thinModel (θ : ProbabilityMeasure ℝ × ℝ) := normalLocationLaw θ.1 (positiveVariance θ.2)

theorem thinModel_probability (θ : ProbabilityMeasure ℝ × ℝ) :
    IsProbabilityMeasure (thinModel θ) := sumLaw_probability _

attribute [local instance] thinModel_probability thinProduct_probability

theorem BroadTarget.thin_bound {P : Measure ℝ} [IsProbabilityMeasure P] (h : BroadTarget P) :
    ∀ᶠ n : ℕ in atTop,
      thinProduct.real {θ | √(hellingerSq P (thinModel θ)).toReal ≤ mixingRadius n} ≤
        (thinBase.real univ)⁻¹*exp (-((n:ℝ)^2)/2) :=
  h.thin_prior thinDirichlet_law variancePrior (fun θ => positiveVariance θ.2)
    (fun θ => positiveVariance_pos θ.2)

theorem BroadTarget.prior_failure {P : Measure ℝ} [IsProbabilityMeasure P] (h : BroadTarget P)
    {a : ℝ} (ha : 1/1024 < a) (t k A : ℝ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      thinProduct.real {θ | InPriorBall P (thinModel θ) k (A*powerLogRate a t n)} <
        exp (-(C*n*powerLogRate a t n^2)) := by
  filter_upwards [h.thin_bound,powerLogRate_small ha t A,
    exp_quadratic_gap ha t (inv_pos.mpr thinBase_pos) hc] with n hn hr he
  exact lt_of_le_of_lt (measureReal_mono (fun θ hθ =>
    (InPriorBall.root_bound hθ).trans hr)) (hn.trans_lt he)

theorem supersmooth_prior_failure (A : ℝ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      thinProduct.real {θ | InPriorBall broadGaussian (thinModel θ) 2
        (A*powerLogRate (1/2) (5/4) n)} < exp (-(C*n*powerLogRate (1/2) (5/4) n^2)) :=
  broadGaussian_target.prior_failure (by norm_num) _ _ _ hc

theorem ordinary_prior_failure (A : ℝ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      thinProduct.real {θ | InPriorBall laplaceTruth (thinModel θ) 2
        (A*powerLogRate (1/4) (7/4) n)} < exp (-(C*n*powerLogRate (1/4) (7/4) n^2)) :=
  laplaceTruth_target.prior_failure (by norm_num) _ _ _ hc

end NonparametricBayes
