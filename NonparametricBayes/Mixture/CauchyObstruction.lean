/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.CauchyRegularity
public import NonparametricBayes.Mixture.LocationTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The tail condition after (9.10) is needed
GV (2017), Lemma 9.11, pp. 241–244. The two numbered smoothness
and moment hypotheses alone cannot guarantee the claimed rate
for mixing laws on a polylogarithmic support. The obstruction
allows arbitrary probability mixing laws, including atomic ones.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem IsUnitDensity.mass {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
    (h : IsUnitDensity μ p) {E : Set X} (he : MeasurableSet E) :
    (profileLaw μ p).real E = ∫ x in E, p x ∂μ := by
  rw [measureReal_def,profileLaw,withDensity_apply _ he,
    ← ofReal_integral_eq_lintegral_ofReal h.2.2.1.integrableOn (ae_restrict_of_ae h.2.1),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae h.2.1))]

theorem cauchyProfile_tail {a : ℝ} (ha : 0 ≤ a) :
    π⁻¹/((a+2)^2+1) ≤ (profileLaw volume cauchyProfile).real (Ici (a+1)) := by
  have hi := cauchyProfile_unit.probability
  let E := Ico (a+1) (a+2)
  have he : MeasurableSet E := measurableSet_Ico
  have hm : volume.real E = 1 := by
    unfold E
    rw [Real.volume_real_Ico_of_le (by linarith : a+1 ≤ a+2)]
    ring
  have hf : volume E ≠ ∞ := by unfold E;rw [Real.volume_Ico];exact ENNReal.ofReal_ne_top
  refine le_trans ?_ (measureReal_mono (show E ⊆ Ici (a+1) from fun _ hx => hx.1))
  rw [cauchyProfile_unit.mass he]
  calc
    _ = ∫ _x in E, π⁻¹/((a+2)^2+1) := by rw [setIntegral_const,hm,one_smul]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const hf) cauchyProfile_unit.2.2.1.integrableOn he
      intro x hx
      rw [cauchyProfile_eval]
      have hx₁ : 0 ≤ x := by linarith [hx.1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left (pow_le_pow_left₀ hx₁ hx.2.le 2) _)

theorem cauchy_location_necessary {a σ B : ℝ} (ha : 0 ≤ a)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hs : ∀ᵐ z ∂F, z ≤ a)
    (h : √(hellingerSq (profileLaw volume cauchyProfile)
      (sumLaw (F.prod (gaussianReal 0 (σ^2).toNNReal)))).toReal ≤ B*σ^2) :
    π⁻¹ ≤ (1+2*B)*(((a+2)*σ)^2+σ^2) := by
  have hp := cauchyProfile_unit.probability
  have hq := sumLaw_probability (F.prod (gaussianReal 0 (σ^2).toNNReal))
  have he := (cauchyProfile_tail ha).trans (mass_le_hellinger _
    (sumLaw (F.prod (gaussianReal 0 (σ^2).toNNReal))) measurableSet_Ici)
  have ht := gaussian_location_tail (σ^2).toNNReal hs
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at ht
  have hu : π⁻¹/((a+2)^2+1) ≤ (1+2*B)*σ^2 := by linarith
  exact ((div_le_iff₀ (by positivity)).mp hu).trans_eq (by ring)

theorem cauchy_support_obstruction (A b B : ℝ) (ha : 0 ≤ A) {s₀ : ℝ} (hs : 0 < s₀) :
    ∃ σ ∈ Ioo (0:ℝ) s₀, σ < 1 ∧ ∀ F : Measure ℝ, IsProbabilityMeasure F →
      (∀ᵐ z ∂F, z ≤ A*(-log σ)^b) →
      B*σ^2 < √(hellingerSq (profileLaw volume cauchyProfile)
        (sumLaw (F.prod (gaussianReal 0 (σ^2).toNNReal)))).toReal := by
  have hz : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (fun x : ℝ => x^b*exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b 1 zero_lt_one
  have hu : Tendsto (fun x : ℝ => (A*x^b+2)*exp (-x)) atTop (𝓝 0) := by
    simpa only [add_mul,mul_assoc,mul_zero,add_zero] using
      (ht.const_mul A).add (hz.const_mul 2)
  have hv : Tendsto (fun x : ℝ => (1+2*B)*(((A*x^b+2)*exp (-x))^2+exp (-x)^2))
      atTop (𝓝 0) := by
    simpa using ((hu.pow 2).add (hz.pow 2)).const_mul (1+2*B)
  obtain ⟨x,hx,hx',hx''⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hz.eventually (gt_mem_nhds hs)).and (hv.eventually (gt_mem_nhds (inv_pos.mpr pi_pos))))).exists
  refine ⟨exp (-x),⟨exp_pos _,hx'⟩,exp_lt_one_iff.mpr (by linarith),?_⟩
  intro F hi hf
  rw [log_exp,neg_neg] at hf
  exact lt_of_not_ge (fun h => hx''.not_ge (cauchy_location_necessary (by positivity) hf h))

end NonparametricBayes
