/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianCompression
public import NonparametricBayes.Mixture.SigmaProduct

/-! # A lower probability bound under dilation
Nieman and Szabó, arXiv:2504.03321v1, (9), (14), PDF pp. 6–7.
The estimate holds for every measurable subset of a finite
standard Gaussian array, with the exact dimension power.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

def inflatedVariance (c : ℝ) : ℝ≥0 := ⟨(c⁻¹)^2,sq_nonneg _⟩

theorem inflatedVariance_ne {c : ℝ} (hc : 0 < c) : inflatedVariance c ≠ 0 :=
  NNReal.coe_ne_zero.mp (sq_pos_of_pos (inv_pos.mpr hc)).ne'

theorem ofReal_mul_gaussianPDF_le_gaussianPDF_zero {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) (x : ℝ) :
    ENNReal.ofReal c * gaussianPDF 0 1 x ≤ gaussianPDF 0 (inflatedVariance c) x := by
  have hv : (inflatedVariance c:ℝ) = (c⁻¹)^2 := rfl
  have he : (√(2*π*(inflatedVariance c:ℝ)))⁻¹ = c*(√(2*π))⁻¹ := by
    rw [hv,sqrt_mul (by positivity),sqrt_sq (by positivity),mul_inv_rev,inv_inv]
  rw [gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul hc.le,gaussianPDFReal,gaussianPDFReal,
    NNReal.coe_one,mul_one,mul_one,he,← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by positivity))
  rw [hv,neg_div,neg_div]
  have hi : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hu
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by nlinarith))

variable {J : Type*} [Fintype J]

theorem withDensity_pi_volume_eq_normalProduct {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi (fun _ : J => (volume : Measure ℝ))).withDensity
      (fun z => ∏ j, gaussianPDF 0 v (z j)) = normalProduct (fun _ => 0) (fun _ => v) :=
  pi_withDensity_sigma_eq (P := fun _ : J => gaussianReal 0 v)
    (Q := fun _ => volume) (f := fun _ => gaussianPDF 0 v)
    (fun _ => measurable_gaussianPDF _ _)
    (fun _ => (gaussianReal_of_var_ne_zero _ hv).symm)

theorem normal_dilation_le {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    {A : Set (J → ℝ)} (ha : MeasurableSet A) :
    ENNReal.ofReal (c^Fintype.card J) * standardRows J A ≤
      standardRows J ((fun z i => c⁻¹*z i) ⁻¹' A) := by
  let f := fun _ : J => fun x : ℝ => c⁻¹*x
  let F := fun z : J → ℝ => fun i => f i (z i)
  have hf (i) : Measurable (f i) := measurable_const.mul measurable_id
  have hm : Measurable F := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply _)
  have he (i) : (gaussianReal 0 1).map (f i) = gaussianReal 0 (inflatedVariance c) := by
    unfold f
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    rfl
  have hl : (standardRows J).map F =
      normalProduct (fun _ => 0) (fun _ => inflatedVariance c) := by
    unfold F standardRows normalProduct
    rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable)]
    simp_rw [he]
  change _ ≤ standardRows J (F ⁻¹' A)
  rw [← Measure.map_apply hm ha,hl,standardRows,
      ← withDensity_pi_volume_eq_normalProduct one_ne_zero,
    ← withDensity_pi_volume_eq_normalProduct (inflatedVariance_ne hc),withDensity_apply _
      ha,withDensity_apply _ ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hh :=
      Finset.prod_le_prod (s := Finset.univ) fun i _ => ofReal_mul_gaussianPDF_le_gaussianPDF_zero
        hc hu (z i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← ENNReal.ofReal_pow hc.le] at hh
  exact hh

def euclideanMass (J : Type*) [Fintype J] (r : ℝ) :=
  (standardRows J).real {z | √(rowEnergy z) ≤ r}

theorem euclideanMass_mono (J : Type*) [Fintype J] : Monotone (euclideanMass J) := by
  have := isProbabilityMeasure_standardRows J
  intro r s hrs
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => le_trans h hrs)

theorem pow_mul_euclideanMass_le_euclideanMass (J : Type*) [Fintype J] {c : ℝ} (hc : 0 < c)
    (hu : c ≤ 1)
    (r : ℝ) : c^Fintype.card J * euclideanMass J r ≤ euclideanMass J (c*r) := by
  have := isProbabilityMeasure_standardRows J
  have ha : MeasurableSet {z : J → ℝ | √(rowEnergy z) ≤ r} :=
    measurableSet_le (by unfold rowEnergy; fun_prop) measurable_const
  have ht := normal_dilation_le hc hu ha
  have he (z : J → ℝ) : √(rowEnergy (fun i => c⁻¹*z i)) = c⁻¹*√(rowEnergy z) := by
    simp only [rowEnergy,mul_pow,← Finset.mul_sum]
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  have hh : (fun z : J → ℝ => fun i => c⁻¹*z i) ⁻¹' {z | √(rowEnergy z) ≤ r} =
      {z | √(rowEnergy z) ≤ c*r} := by
    ext z
    rw [mem_preimage,mem_ofPred_eq,he,inv_mul_le_iff₀ hc,mem_ofPred_eq]
  rw [hh] at ht
  have h := ENNReal.toReal_mono (measure_ne_top _ _) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

end NonparametricBayes
