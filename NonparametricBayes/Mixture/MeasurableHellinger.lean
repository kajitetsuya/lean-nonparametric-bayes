/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixtureRateFailure
public import NonparametricBayes.Fractional.FractionalWeight

/-! # Measurability of Hellinger loss for a probability kernel
GV (2017), Theorem 9.9, p. 241 and Lemma B.5, p. 520.
The transform at one half avoids choosing a common dominating
measure for the whole model.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
namespace NonparametricBayes
open Hellinger

theorem measurable_kernel_hellinger {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (P : Measure X) [IsProbabilityMeasure P] (K : Kernel Θ X) [IsMarkovKernel K] :
    Measurable (fun θ => √(hellingerSq P (K θ)).toReal) := by
  have h := measurable_candidate_transform (q := fun θ => K θ)
    (measurable_ratio P K) (ratio_ae P K) (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
  have he (θ : Θ) : (hellingerSq P (K θ)).toReal =
      2*(1-hellingerTransform (K θ) P (1/2)) := by
    rw [hellingerTransform_half_eq_affinity,affinity,hellingerSq_symm P]
    ring
  simp_rw [he]
  exact (measurable_const.mul (measurable_const.sub h)).sqrt

theorem measurable_mixtureLoss (P : Measure ℝ) [IsProbabilityMeasure P] :
    Measurable (mixtureLoss P) := by
  have hi := isMarkovKernel_thinSampling
  unfold mixtureLoss
  simpa only [thinSampling_eq] using measurable_kernel_hellinger P thinSampling

end NonparametricBayes
