/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PrimitiveCdf
public import NonparametricBayes.PolyaTree.BridgeContrasts

/-! # Variances of evaluation contrasts of a distribution function
Castillo (2017), Theorem 2, p. 2079. On the interval a linear
combination of evaluations is represented by a test that is a
finite sum of lower-interval indicators. Its variance gives
the Brownian bridge quadratic form.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped unitInterval Topology
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

def stepContrast (x : J → I) (w : J → ℝ) (y : I) :=
  ∑ i, w i*(Iic (x i)).indicator (1 : I → ℝ) y

def rampContrast (x : J → I) (w : J → ℝ) (l : List Bool) :=
  ∑ i, w i*dyadicRamp l (x i)

def bridgeQuadratic (P : Measure I) (x : J → I) (w : J → ℝ) :=
  (∫ y, (stepContrast x w y)^2 ∂P) - (∫ y, stepContrast x w y ∂P)^2

theorem rampContrast_le (x : J → I) (w : J → ℝ) (l : List Bool) :
    |rampContrast x w l| ≤ ∑ i, |w i| := by
  unfold rampContrast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (dyadicRamp_mem_Icc_zero _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (dyadicRamp_mem_Icc_zero _ _).2

theorem ae_tendsto_rampContrast {P : Measure I} (hp : P ≪ volume) (x : J → I) (w : J → ℝ) :
    ∀ᵐ y ∂P, Tendsto (fun j => rampContrast x w (pathNode (dyadicCode y) j))
      atTop (𝓝 (stepContrast x w y)) := by
  have hn : ∀ᵐ y ∂P, ∀ i, y ≠ x i := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simpa only [not_not,ofPred_eq_eq_singleton] using (hp (measure_singleton (x i)) : P {x i} = 0)
  filter_upwards [hn] with y hy
  exact tendsto_finsetSum univ fun i _ => (tendsto_rampAt (hy i)).const_mul (w i)

theorem tendsto_levelVariance {P : Measure I} [IsProbabilityMeasure P] (hp : P ≪ volume)
    (x : J → I) (w : J → ℝ) :
    Tendsto (fun j => levelVariance (P.map dyadicCode) j (rampContrast x w))
      atTop (𝓝 (bridgeQuadratic P x w)) := by
  let F := fun j y => rampContrast x w (pathNode (dyadicCode y) j)
  let K := ∑ i, |w i|
  have hm (j : ℕ) : Measurable (F j) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_rampAt _ _)
  have ht := ae_tendsto_rampContrast hp x w
  have h₁ := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
    (f := stepContrast x w) (fun _ => K) (fun j => (hm j).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact rampContrast_le _ _ _) ht
  have h₂ := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun j y => (F j y)^2) (f := fun y => (stepContrast x w y)^2)
    (fun _ => K^2) (fun j => ((hm j).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun y => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (rampContrast_le _ _ _) 2)
    (ht.mono fun _ h => h.pow 2)
  refine (h₂.sub (h₁.pow 2)).congr fun j => ?_
  rw [levelVariance,level_sum_integral P j (fun l => (rampContrast x w l)^2),
    level_sum_integral P j (rampContrast x w)]

end NonparametricBayes
