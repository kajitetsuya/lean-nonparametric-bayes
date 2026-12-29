/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.GaussianShiftRatio

/-! # Cross moments of Gaussian likelihoods
Han, arXiv:1704.07513v3, Theorem 2.3, PDF pp. 7–8.
The cross moment is the exponential of the inner product. The
finite mixture may use arbitrary weights, including signed weights.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_shiftLaw

variable {ι I : Type*} [Fintype ι] [Fintype I]

theorem shift_mean_one (m : ι → ℝ) :
    Integrable (fun x => exp (shiftScore m x)) (shiftLaw 0) ∧
    (∫ x, exp (shiftScore m x) ∂shiftLaw 0) = 1 := by
  have he : (∫⁻ x, ENNReal.ofReal (exp (shiftScore m x)) ∂shiftLaw 0) = 1 := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,shift_reference_eq,
        measure_univ]
  have hp : 0 ≤ᵐ[shiftLaw (0 : ι → ℝ)] (fun x => exp (shiftScore m x)) :=
    ae_of_all _ fun _ => (exp_pos _).le
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (Measurable.aestronglyMeasurable (by unfold shiftScore;fun_prop)) hp).mp (by rw [he];exact ENNReal.one_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  refine ⟨hi,?_⟩
  have hh := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),ENNReal.toReal_one] at hh

theorem shift_cross (m u : ι → ℝ) :
    Integrable (fun x => exp (shiftScore m x)*exp (shiftScore u x)) (shiftLaw 0) ∧
    (∫ x, exp (shiftScore m x)*exp (shiftScore u x) ∂shiftLaw 0) = exp (projection m u) := by
  have he (x) : exp (shiftScore m x)*exp (shiftScore u x) =
      exp (projection m u)*exp (shiftScore (m+u) x) := by
    rw [← exp_add,← exp_add]
    unfold shiftScore projection
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply];ring)
  simp_rw [he]
  obtain ⟨hi,hm⟩ := shift_mean_one (m+u)
  exact ⟨hi.const_mul _,by rw [integral_const_mul,hm,mul_one]⟩

def shiftLikelihoodSum (w : I → ℝ) (m : I → ι → ℝ) (x : ι → ℝ) :=
  ∑ i, w i * exp (shiftScore (m i) x)

theorem shiftAverage_mean (w : I → ℝ) (m : I → ι → ℝ) :
    Integrable (shiftLikelihoodSum w m) (shiftLaw 0) ∧
    (∫ x, shiftLikelihoodSum w m x ∂shiftLaw 0) = ∑ i, w i := by
  have hi (i) := (shift_mean_one (m i)).1.const_mul (w i)
  unfold shiftLikelihoodSum
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(shift_mean_one _).2,mul_one]

theorem shiftAverage_square (w : I → ℝ) (m : I → ι → ℝ) :
    Integrable (fun x => shiftLikelihoodSum w m x ^ 2) (shiftLaw 0) ∧
    (∫ x, shiftLikelihoodSum w m x ^ 2 ∂shiftLaw 0) =
      ∑ i, ∑ j, (w i*w j)*exp (projection (m i) (m j)) := by
  let F (i j : I) (x) := (w i*w j)*(exp (shiftScore (m i) x)*exp (shiftScore (m j) x))
  have he (x) : shiftLikelihoodSum w m x ^ 2 = ∑ i, ∑ j, F i j x := by
    rw [sq,shiftLikelihoodSum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have hi (i j) : Integrable (F i j) (shiftLaw 0) :=
    (shift_cross _ _).1.const_mul _
  have hj (i) : Integrable (fun x => ∑ j, F i j x) (shiftLaw 0) :=
    integrable_finsetSum _ fun j _ => hi _ j
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hj i,?_⟩
  rw [integral_finsetSum _ fun i _ => hj i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi _ j]
  unfold F
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,(shift_cross _ _).2]

end NonparametricBayes
