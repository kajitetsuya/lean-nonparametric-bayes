/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GaussianIntervals

/-! # All posterior versions in the normal location model
GV (2017), pp. 6–7 and 257. A nondegenerate observation noise dominates every fixed-truth sampling law through the predictive distribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

variable {v w : ℝ≥0}

theorem scalar_predictive_eq (m : ℝ) (w : ℝ≥0) (hv : 0 < v) :
    gaussianObservation v ∘ₘ gaussianReal m w = gaussianReal m (w+v) := by
  have he := compProd_gaussianReal_add_eq_map_swap m w hv.ne'
  ext A hA
  have hu := congrArg (fun M : Measure (ℝ × ℝ) => M (A ×ˢ univ)) he
  simp only [Measure.compProd_apply_prod hA MeasurableSet.univ,
    Measure.map_apply measurable_swap (hA.prod MeasurableSet.univ),preimage_swap_prod,
    Measure.compProd_apply_prod MeasurableSet.univ hA,measure_univ,setLIntegral_const,
    one_mul,setLIntegral_univ] at hu
  rw [Measure.bind_apply hA (gaussianObservation _).aemeasurable]
  exact hu.symm

theorem scalar_posterior (m : ℝ) (w : ℝ≥0) (hv : 0 < v) :
    IsPosterior (gaussianReal m w) (gaussianObservation v) (gaussianPosterior m w v) := by
  rw [IsPosterior,scalar_predictive_eq _ _ hv]
  exact compProd_gaussianReal_add_eq_map_swap m w hv.ne'

theorem sampling_unique_ae_eq {m : ℝ} (t : ℝ) (hv : 0 < v)
    {Q : Kernel ℝ ℝ} [IsFiniteKernel Q]
    (hQ : IsPosterior (gaussianReal m w) (gaussianObservation v) Q) :
    Q =ᵐ[gaussianReal t v] gaussianPosterior m w v := by
  apply hQ.ae_eq (scalar_posterior m w hv)
  rw [scalar_predictive_eq _ _ hv]
  exact (gaussianReal_absolutelyContinuous t hv.ne').trans
    (gaussianReal_absolutelyContinuous' m (by positivity))

theorem ae_measure_credible_eq_nominal (t z : ℝ) (hw : 0 < w) (hv : 0 < v)
    {Q : Kernel ℝ ℝ} [IsFiniteKernel Q]
    (hQ : IsPosterior (gaussianReal 0 w) (gaussianObservation v) Q) :
    ∀ᵐ y ∂gaussianReal t v, Q y (credible w v z y) = nominal z := by
  filter_upwards [sampling_unique_ae_eq t hv hQ] with y hy
  rw [hy]
  exact measure_gaussianPosterior_credible_eq_nominal hw hv z y

theorem lintegral_gaussianReal_eq_ofReal_coordinateRisk (t : ℝ) (hv : 0 < v)
    {Q : Kernel ℝ ℝ} [IsFiniteKernel Q]
    (hQ : IsPosterior (gaussianReal 0 w) (gaussianObservation v) Q) :
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x-t)^2) ∂Q y ∂gaussianReal t v) =
      ENNReal.ofReal (coordinateRisk 0 t w v) := by
  rw [← NonparametricBayes.lintegral_gaussianReal_eq_ofReal_coordinateRisk]
  apply lintegral_congr_ae
  filter_upwards [sampling_unique_ae_eq t hv hQ] with y hy
  rw [hy]

end NonparametricBayes.CredibleInterval
