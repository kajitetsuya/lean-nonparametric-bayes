/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.BroadGaussian

/-! # The two-Gaussian target meets both event bounds
GV (2017), Proposition 9.14(i), pp. 246–247. The variance one
component gives a central mass bound. Integrating the broad
component over a single unit interval gives the other bound.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
namespace NonparametricBayes

theorem le_gaussian_interval {v : ℝ≥0} (hv : 0 < v) {r : ℝ} (hr : 1 ≤ r) :
    (√(2*π*v))⁻¹*exp (-(4*r)^2/(2*v)) ≤ (gaussianReal 0 v).real (Ici (3*r)) := by
  have hp : IsUnitDensity volume (gaussianPDFReal 0 v) :=
    ⟨by fun_prop,ae_of_all _ (gaussianPDFReal_nonneg _ _),integrable_gaussianPDFReal _ _,
      integral_gaussianPDFReal_eq_one _ hv.ne'⟩
  refine le_trans ?_ (measureReal_mono
    (show Ico (3*r) (3*r+1) ⊆ Ici (3*r) from fun _ hx => hx.1))
  rw [gaussianReal_of_var_ne_zero _ hv.ne']
  change _ ≤ (profileLaw volume (gaussianPDFReal 0 v)).real _
  rw [hp.measureReal_profileLaw_eq_integral_restrict measurableSet_Ico]
  let d := (√(2*π*v))⁻¹*exp (-(4*r)^2/(2*v))
  have he : (∫ _ : ℝ in Ico (3*r) (3*r+1), d) = d := by
    rw [setIntegral_const,Real.volume_real_Ico_of_le (by linarith),
      add_sub_cancel_left,one_smul]
  refine he.ge.trans ?_
  refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) hp.2.2.1.integrableOn measurableSet_Ico ?_
  intro x hx
  unfold d
  simp only [gaussianPDFReal_def,sub_zero]
  have ht : x^2 ≤ (4*r)^2 :=
    pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg ht) (by positivity))) (by positivity)

theorem broadTarget_broadGaussian : BroadTarget broadGaussian := by
  constructor
  · rw [broadGaussian,halfMixture_mass]
    linarith [le_gaussian_unit_center,
      (measureReal_nonneg : 0 ≤ (gaussianReal 0 40001).real (Icc (-2) 2))]
  let C := (√(2*π*40001))⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hh : Tendsto (fun r : ℝ => exp (-(r^2)/2048-(-(4*r)^2/(2*40001)))) atTop (𝓝 0) := by
    have hc : 0 < (1/2048-16/(2*40001):ℝ) := by norm_num
    have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_mul_atTop hc
    refine (tendsto_exp_neg_atTop_nhds_zero.comp ht).congr ?_
    exact fun r => by dsimp;congr 1;ring
  filter_upwards [eventually_ge_atTop (1:ℝ),hh.eventually (gt_mem_nhds
    (by positivity : 0 < C/8))] with r hr he
  have hl := le_gaussian_interval (v := 40001) (by norm_num) hr
  norm_num only [NNReal.coe_ofNat] at hl
  change exp (-(r^2)/2048-(-(4*r)^2/(2*40001))) < C/8 at he
  rw [exp_sub,div_lt_iff₀ (exp_pos _)] at he
  rw [broadGaussian,halfMixture_mass,mixtureThreshold]
  unfold C at he
  linarith [(measureReal_nonneg : 0 ≤ (gaussianReal 0 1).real (Ici (3*r)))]

end NonparametricBayes
