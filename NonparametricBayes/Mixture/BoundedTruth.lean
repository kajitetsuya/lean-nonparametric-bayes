/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.GaussianFloorKL
public import NonparametricBayes.Mixture.BroadTruth
public import NonparametricBayes.Mixture.LaplaceTruth
public import NonparametricBayes.Mixture.ExponentialTail

/-! # KL witness inputs for two mixture examples
GV (2017), Theorem 9.9, p. 241. Both examples have finite
second moments and uniformly bounded densities, independently
of the small-ball obstruction.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem laplace_bounded_second : BoundedSecond laplaceTruth := by
  refine ⟨?_,fun x => ENNReal.ofReal (laplaceProfile x),1,
    isUnitDensity_laplaceProfile.1.ennreal_ofReal,rfl,?_⟩
  · have hi :=
      isUnitDensity_laplaceProfile.integrable_exp_two_mul_norm (a := 0) zero_lt_one zero_le_one
      zero_lt_one (ae_of_all _ fun x _ => by
        simpa only [one_mul,rpow_one,pow_one] using laplaceProfile_le_exp x)
    rw [laplaceTruth,profileLaw,integrable_withDensity_iff_integrable_smul'
      isUnitDensity_laplaceProfile.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hi.const_mul 8).mono' (by
      apply Measurable.aestronglyMeasurable
      have := isUnitDensity_laplaceProfile.1
      fun_prop) ?_
    refine ae_of_all _ fun x => ?_
    have he := pow_div_factorial_le_exp (|x|/2) (by positivity) 2
    norm_num [Nat.factorial] at he
    rw [smul_eq_mul,ENNReal.toReal_ofReal (laplaceProfile_pos x).le,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (laplaceProfile_pos x).le (sq_nonneg _))]
    have ht : x^2 ≤ 8*exp (|x|/2) := by nlinarith [sq_abs x]
    have hh := mul_le_mul_of_nonneg_left ht (laplaceProfile_pos x).le
    rw [Real.norm_eq_abs,rpow_one,show 1/2*|x| = |x|/2 by ring]
    linarith
  intro x
  rw [ENNReal.toReal_ofReal (laplaceProfile_pos x).le,laplaceProfile]
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))]

theorem toReal_gaussianPDF_zero_le (v : ℝ≥0) (x : ℝ) :
    (gaussianPDF 0 v x).toReal ≤ (√(2*π*v))⁻¹ := by
  rw [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

theorem broadGaussian_bounded_second : BoundedSecond broadGaussian := by
  let f := gaussianPDF 0 1
  let g := gaussianPDF 0 40001
  let a := ENNReal.ofReal (1/2)
  have hf : Measurable f := measurable_gaussianPDF _ _
  have hg : Measurable g := measurable_gaussianPDF _ _
  refine ⟨((normal_pow_integrable 0 1 2).add_measure
    (normal_pow_integrable 0 40001 2)).smul_measure ENNReal.ofReal_ne_top,
    a • (f+g),a.toReal*((√(2*π*((1:ℝ≥0):ℝ)))⁻¹+(√(2*π*((40001:ℝ≥0):ℝ)))⁻¹),
    measurable_const.smul (hf.add hg),?_,?_⟩
  · rw [withDensity_smul _ (hf.add hg),withDensity_add_left hf,
      broadGaussian,halfMixture,gaussianReal_of_var_ne_zero _ one_ne_zero,
      gaussianReal_of_var_ne_zero _ (by norm_num : (40001:ℝ≥0) ≠ 0)]
  intro x
  rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,ENNReal.toReal_mul,
    ENNReal.toReal_add (show f x ≠ ∞ from gaussianPDF_lt_top.ne)
      (show g x ≠ ∞ from gaussianPDF_lt_top.ne)]
  exact mul_le_mul_of_nonneg_left (add_le_add (toReal_gaussianPDF_zero_le _ x)
    (toReal_gaussianPDF_zero_le _ x)) ENNReal.toReal_nonneg

end NonparametricBayes
