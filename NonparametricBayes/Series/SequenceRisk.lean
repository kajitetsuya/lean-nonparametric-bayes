/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinatePosterior
public import NonparametricBayes.Series.GaussianConjugacy

/-! # Gaussian sequence posterior and exact Bayes-rule risk
GV (2017), Example 8.6, p. 195 and Theorem 9.21, p. 257.
The exact integrated squared loss separates shrinkage bias, sampling
noise, and posterior spread. All series may be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {ι : Type*}

/-- The product of normal laws with means `m i` and variances `v i`, over any index type. -/
def sequenceLaw (m : ι → ℝ) (v : ι → ℝ≥0) :=
  Measure.infinitePi (fun i => gaussianReal (m i) (v i))

instance isProbabilityMeasure_sequenceLaw (m : ι → ℝ) (v : ι → ℝ≥0) :
    IsProbabilityMeasure (sequenceLaw m v) := by
  unfold sequenceLaw;infer_instance

/-- The normal sequence model with noise variances `v i`. -/
def sequenceExperiment (v : ι → ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  coordinateKernel (X := fun _ : ι => ℝ) (Y := fun _ => ℝ) (fun i => gaussianObservation (v i))

def sequencePosterior (m : ι → ℝ) (w v : ι → ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  coordinateKernel (X := fun _ : ι => ℝ) (Y := fun _ => ℝ)
    (fun i => gaussianPosterior (m i) (w i) (v i))

instance isMarkovKernel_sequenceExperiment (v : ι → ℝ≥0) :
    IsMarkovKernel (sequenceExperiment v) := by
  unfold sequenceExperiment;infer_instance

instance isMarkovKernel_sequencePosterior (m : ι → ℝ) (w v : ι → ℝ≥0) :
    IsMarkovKernel (sequencePosterior m w v) := by unfold sequencePosterior;infer_instance

theorem sequencePosterior_isPosterior (m : ι → ℝ) (w v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    IsPosterior (sequenceLaw m w) (sequenceExperiment v) (sequencePosterior m w v) :=
  coordinate_posterior (π := fun i => gaussianReal (m i) (w i))
    (K := fun i => gaussianObservation (v i))
    (R := fun i => gaussianPosterior (m i) (w i) (v i))
    (ν := fun i => gaussianReal (m i) (w i + v i))
      (fun i => compProd_gaussianReal_add_eq_map_swap _ _ (hv i))

theorem normal_affine_mse_eq (m a b : ℝ) (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal ((a+b*(x-m))^2) ∂gaussianReal m v) =
      ENNReal.ofReal (a^2+b^2*v) := by
  obtain ⟨hi,he⟩ := quadraticNoise_second 0 b a v
  obtain ⟨hu,hv⟩ :=
      integrable_gaussianReal_and_integral_gaussianReal_eq m v
        (f := fun x => (a + quadraticNoise 0 b v x)^2)
    (by unfold quadraticNoise;fun_prop) hi
  have hh := hv.trans he
  simp only [quadraticNoise,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hu hh
  rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ => sq_nonneg _),hh]

def coordinateRisk (m t : ℝ) (w v : ℝ≥0) :=
  ((1-shrinkage w v)*(m-t))^2 + (shrinkage w v)^2 * (v:ℝ) + (shrinkVariance w v:ℝ)

theorem lintegral_gaussianReal_eq_ofReal_coordinateRisk (m t : ℝ) (w v : ℝ≥0) :
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x-t)^2) ∂gaussianPosterior m w v y ∂gaussianReal t v) =
      ENNReal.ofReal (coordinateRisk m t w v) := by
  let a := (1-shrinkage w v)*(m-t)
  have he (y : ℝ) : (∫⁻ x, ENNReal.ofReal ((x-t)^2) ∂gaussianPosterior m w v y) =
      ENNReal.ofReal ((a+shrinkage w v*(y-t))^2) + ENNReal.ofReal (shrinkVariance w v) := by
    have h :=
        normal_affine_mse_eq (shrinkMean m w v y) (a+shrinkage w v*(y-t)) 1 (shrinkVariance w v)
    have hx (x : ℝ) : a+shrinkage w v*(y-t)+1*(x-shrinkMean m w v y) = x-t := by
      unfold a shrinkMean;ring
    simp_rw [hx,one_pow,one_mul,ENNReal.ofReal_add (sq_nonneg _) (NNReal.coe_nonneg _)] at h
    exact h
  simp_rw [he]
  rw [lintegral_add_right _ measurable_const,normal_affine_mse_eq,lintegral_const,
    measure_univ,mul_one,← ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _)]
  rfl

def sequenceLoss (t x : ι → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal ((x i-t i)^2)

theorem lintegral_sequenceLaw_eq [Countable ι] (m t : ι → ℝ) (w v : ι → ℝ≥0) :
    (∫⁻ y, ∫⁻ x, sequenceLoss t x ∂sequencePosterior m w v y ∂sequenceLaw t v) =
      ∑' i, ENNReal.ofReal (coordinateRisk (m i) (t i) (w i) (v i)) := by
  have he (y : ι → ℝ) :
      (∫⁻ x, sequenceLoss t x ∂sequencePosterior m w v y) =
        ∑' i, ∫⁻ x, ENNReal.ofReal ((x-t i)^2) ∂gaussianPosterior (m i) (w i) (v i) (y i) := by
    unfold sequenceLoss
    rw [lintegral_tsum (fun i => (show Measurable (fun x : ι → ℝ => ENNReal.ofReal ((x i-t i)^2)) by fun_prop).aemeasurable)]
    refine tsum_congr fun i => ?_
    exact (measurePreserving_eval_infinitePi
      (fun j => gaussianPosterior (m j) (w j) (v j) (y j)) i).lintegral_comp
        (f := fun x => ENNReal.ofReal ((x-t i)^2)) (by fun_prop)
  simp_rw [he]
  have hm (i) : Measurable (fun y => ∫⁻ x, ENNReal.ofReal ((x-t i)^2)
      ∂gaussianPosterior (m i) (w i) (v i) y) :=
    (show Measurable (fun x : ℝ => ENNReal.ofReal ((x-t i)^2)) by fun_prop).lintegral_kernel
  rw [lintegral_tsum (f := fun i (y : ι → ℝ) => ∫⁻ x, ENNReal.ofReal ((x-t i)^2)
    ∂gaussianPosterior (m i) (w i) (v i) (y i)) (fun i => ((hm i).comp (measurable_pi_apply i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  exact ((measurePreserving_eval_infinitePi (fun j => gaussianReal (t j) (v j)) i).lintegral_comp
    (hm i)).trans (lintegral_gaussianReal_eq_ofReal_coordinateRisk _ _ _ _)

end NonparametricBayes
