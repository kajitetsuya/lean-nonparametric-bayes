/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianTesting
public import NonparametricBayes.GaussianProcess.NormalFourth
public import NonparametricBayes.Mixture.SigmaProduct

/-! # Likelihood ratios in a finite Gaussian shift experiment
Han, arXiv:1704.07513v3, Assumption A and (2.3), PDF p. 5.
All shifts share the same unit-noise reference probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {ι : Type*} [Fintype ι]

def shiftScore (m x : ι → ℝ) := ∑ i, (x i*m i-(m i)^2/2)

def shiftLaw (m : ι → ℝ) := normalProduct m (fun _ => 1)

theorem isProbabilityMeasure_shiftLaw (m : ι → ℝ) : IsProbabilityMeasure (shiftLaw m) :=
  isProbabilityMeasure_normalProduct _ _

attribute [local instance] isProbabilityMeasure_shiftLaw

theorem shift_density_eq (m b : ι → ℝ) :
    (shiftLaw b).withDensity (fun x => ENNReal.ofReal (exp (shiftScore m x-shiftScore b x))) =
      shiftLaw m := by
  let g (u v y : ℝ) := ENNReal.ofReal (exp ((y*u-u^2/2)-(y*v-v^2/2)))
  have hg (u v) : (gaussianReal v 1).withDensity (g u v) = gaussianReal u 1 := by
    rw [gaussianReal_of_var_ne_zero v one_ne_zero,gaussianReal_of_var_ne_zero u one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold g;fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
    change gaussianPDF v 1 y * g u v y = gaussianPDF u 1 y
    simp only [gaussianPDF,g]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal,gaussianPDFReal,mul_assoc,← exp_add]
    simp only [NNReal.coe_one]
    congr 3
    ring
  have he (x) : ENNReal.ofReal (exp (shiftScore m x-shiftScore b x)) =
      ∏ i, g (m i) (b i) (x i) := by
    rw [shiftScore,shiftScore,← Finset.sum_sub_distrib,exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  simp_rw [he]
  exact pi_withDensity_sigma_eq (P := fun i => gaussianReal (m i) 1)
    (Q := fun i => gaussianReal (b i) 1) (f := fun i => g (m i) (b i))
    (fun _ => by unfold g;fun_prop) (fun i => hg _ _)

theorem shift_reference_eq (m : ι → ℝ) :
    (shiftLaw 0).withDensity (fun x => ENNReal.ofReal (exp (shiftScore m x))) = shiftLaw m := by
  simpa [shiftScore] using shift_density_eq m 0

theorem shiftScore_sub_shiftScore_eq_projection (m b x : ι → ℝ) :
    shiftScore m x-shiftScore b x =
      projection (m-b) x - projection (m-b) m + designSum b m/2 := by
  unfold shiftScore projection designSum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply];ring

theorem projection_mean (m a : ι → ℝ) :
    Integrable (projection a) (shiftLaw m) ∧
    (∫ x, projection a x ∂shiftLaw m) = projection a m := by
  have he (i) : MeasurePreserving (fun x => x i) (shiftLaw m) (gaussianReal (m i) 1) :=
    measurePreserving_eval (fun i => gaussianReal (m i) 1) i
  have hi (i) : Integrable (fun x => a i*x i) (shiftLaw m) := by
    have h : Integrable (fun x : ℝ => x) (gaussianReal (m i) 1) := by
      simpa using normal_pow_integrable (m i) 1 1
    exact ((he i).integrable_comp_of_integrable h).const_mul _
  unfold projection
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := integral_map (μ := shiftLaw m) (he i).measurable.aemeasurable (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
  rw [(he i).map_eq,integral_id_gaussianReal] at hm
  rw [integral_const_mul]
  exact congrArg (a i * ·) hm.symm

theorem shift_information (m b : ι → ℝ) :
    Integrable (fun x => shiftScore m x-shiftScore b x) (shiftLaw m) ∧
    (∫ x, shiftScore m x-shiftScore b x ∂shiftLaw m) = designSum b m/2 := by
  obtain ⟨hi,he⟩ := projection_mean m (m-b)
  simp_rw [shiftScore_sub_shiftScore_eq_projection]
  refine ⟨(hi.sub (integrable_const _)).add (integrable_const _),?_⟩
  have hi' : Integrable (fun x => projection (m-b) x - projection (m-b) m) (shiftLaw m) :=
    hi.sub (integrable_const _)
  rw [integral_add hi' (integrable_const _),
    integral_sub hi (integrable_const _),he]
  simp

theorem lintegral_shiftLaw_eq (m b : ι → ℝ) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (exp (t*((shiftScore m x-shiftScore b x)-designSum b m/2)))
      ∂shiftLaw m) = ENNReal.ofReal (exp (t^2*designSum b m/2)) := by
  simp_rw [shiftScore_sub_shiftScore_eq_projection,add_sub_cancel_right,mul_sub,
      sub_eq_add_neg (t*_),
    exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by unfold projection;fun_prop),shiftLaw,
    lintegral_normalProduct_eq,projectionVariance_const,NNReal.coe_one,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

end NonparametricBayes
