/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridLaws
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # Finite-rank Gaussian process priors and variational laws
Nieman and Szabó, arXiv:2504.03321v1, (10)–(13), PDF p. 6.
Both the common component prior and the label-specific proposals
are genuine Gaussian processes on the fixed countable design.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes.SpikeSlabGrid
attribute [local instance] isProbabilityMeasure_coeffLaw isProbabilityMeasure_pathComponent

variable {m : ℕ}

theorem iIndepFun_coeffLaw (v : Axis m → ℝ≥0) :
    iIndepFun (fun i (z : Coeff m) => z i) (coeffLaw v) :=
  iIndepFun_pi (μ := fun i => gaussianReal 0 (v i)) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)

theorem measurePreserving_coefficient_eval (v : Axis m → ℝ≥0) (i : Axis m) :
    MeasurePreserving (fun z => z i) (coeffLaw v) (gaussianReal 0 (v i)) :=
  measurePreserving_eval (fun i => gaussianReal 0 (v i)) i

theorem hasGaussianLaw_coeffLaw (v : Axis m → ℝ≥0) :
    HasGaussianLaw (fun z => z) (coeffLaw v) := by
  apply (iIndepFun_coeffLaw v).hasGaussianLaw
  intro i
  refine ⟨(measurable_pi_apply i).aemeasurable,?_⟩
  rw [(measurePreserving_coefficient_eval v i).map_eq]
  infer_instance

def signalProbe (S : Label m) (x : Point) : StrongDual ℝ (Coeff m) :=
  ∑ i, basis S i x • ContinuousLinearMap.proj i

theorem signalProbe_eq_signal (S : Label m) (x : Point) (z : Coeff m) :
    signalProbe S x z = signal S z x := by
  simp [signalProbe,signal,cellSeries,basis,sum_apply,mul_comm]

theorem isGaussianProcess_signal (S : Label m) (v : Axis m → ℝ≥0) :
    IsGaussianProcess (fun x z => signal S z x) (coeffLaw v) := by
  constructor
  intro I
  let L : Coeff m →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun i => signalProbe S i.val)
  have he : (fun z => I.restrict (fun x => signal S z x)) = (fun z => L z) := by
    funext z i
    exact (signalProbe_eq_signal S i.val z).symm
  rw [he]
  exact (hasGaussianLaw_coeffLaw v).map_fun L

theorem isGaussianProcess_pathComponent (S : Label m) (v : Axis m → ℝ≥0) :
    IsGaussianProcess (fun x (f : Path) => f x) (pathComponent S v) := by
  constructor
  intro I
  have hm : Measurable (fun f : Path => I.restrict f) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hs : Measurable (signal S) := (measurable_encode m).comp measurable_prodMk_left
  refine ⟨hm.aemeasurable,?_⟩
  rw [pathComponent_eq_map_signal,Measure.map_map hm hs]
  exact ((isGaussianProcess_signal S v).hasGaussianLaw I).isGaussian_map

theorem coefficient_mean_eq_zero (v : Axis m → ℝ≥0) (i : Axis m) :
    (∫ z, z i ∂coeffLaw v) = 0 := by
  have he :=
      integral_map (μ := coeffLaw v)
        (measurePreserving_coefficient_eval v i).measurable.aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [(measurePreserving_coefficient_eval v i).map_eq,integral_id_gaussianReal] at he
  exact he.symm

theorem signal_mean_eq_zero (S : Label m) (v : Axis m → ℝ≥0) (x : Point) :
    (∫ z, signal S z x ∂coeffLaw v) = 0 := by
  unfold signal cellSeries
  have hi (i) : Integrable (fun z => z i * cellVector (site S) (weight m) i x) (coeffLaw v) :=
    ((measurePreserving_coefficient_eval v i).integrable_comp_of_integrable
      (show Integrable (fun t : ℝ => t) (gaussianReal 0 (v i)) from
        IsGaussian.integrable_id)).mul_const _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_mul_const,coefficient_mean_eq_zero,zero_mul,Finset.sum_const_zero]

theorem integral_coeffLaw_eq_sum (S : Label m) (v : Axis m → ℝ≥0) :
    (∫ z, energy (signal S z) ∂coeffLaw v) = ∑ i, (v i:ℝ) := by
  have hi (i) : Integrable (fun z => (z i)^2) (coeffLaw v) :=
    (measurePreserving_coefficient_eval v i).integrable_comp_of_integrable
      (normal_pow_integrable _ _ _)
  simp only [energy,integral_design_eq_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he :=
      integral_map (μ := coeffLaw v)
        (measurePreserving_coefficient_eval v i).measurable.aemeasurable
    (f := fun x : ℝ => x^2) (by fun_prop)
  rw [(measurePreserving_coefficient_eval v i).map_eq,normal_second_eq] at he
  exact he.symm

end NonparametricBayes.SpikeSlabGrid
