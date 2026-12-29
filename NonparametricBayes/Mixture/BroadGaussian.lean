/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixingMass

/-! # A supersmooth target with central mass and broad tails
GV (2017), §9.4, pp. 240–241 and Proposition 9.14(i), p. 246.
The target is itself a Gaussian location mixture with variance
one. Its mixing law has a Gaussian tail with exponent two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

def halfMixture (P Q : Measure ℝ) :=
  ENNReal.ofReal (1/2) • (P+Q)

theorem isProbabilityMeasure_halfMixture (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (halfMixture P Q) := by
  constructor
  rw [halfMixture,smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul,
    one_add_one_eq_two,← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

theorem halfMixture_mass (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : Set ℝ) :
    (halfMixture P Q).real S = (P.real S+Q.real S)/2 := by
  rw [halfMixture,measureReal_def,smul_apply,smul_eq_mul,add_apply,
    ENNReal.toReal_mul,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold Measure.real
  ring

def broadMix := halfMixture (Measure.dirac 0) (gaussianReal 0 40000)

/-- The equal mixture of the centered normal laws with variances `1` and `40001`. -/
def broadGaussian := halfMixture (gaussianReal 0 1) (gaussianReal 0 40001)

theorem isProbabilityMeasure_broadMix : IsProbabilityMeasure broadMix :=
  isProbabilityMeasure_halfMixture _ _

theorem isProbabilityMeasure_broadGaussian : IsProbabilityMeasure broadGaussian :=
  isProbabilityMeasure_halfMixture _ _

theorem broadGaussian_eq_normalLocationLaw : broadGaussian = normalLocationLaw broadMix 1 := by
  change broadGaussian = broadMix ∗ gaussianReal 0 1
  rw [broadMix,halfMixture,Measure.conv_smul_left,Measure.add_conv,
    gaussianReal_conv_gaussianReal]
  simp [broadGaussian,halfMixture,show (40000:ℝ≥0)+1 = 40001 by norm_num]

theorem le_gaussian_unit_center :
    3/4 ≤ (gaussianReal 0 1).real (Icc (-2:ℝ) 2) := by
  let P := gaussianReal 0 1
  have hi := (integrable_const (μ := P) (1:ℝ)).indicator
    (measurableSet_Icc (a := (-2:ℝ)) (b := 2))
  have hj := (normal_pow_integrable 0 1 2).div_const (4:ℝ)
  have h : (∫ _ : ℝ, (1:ℝ) ∂P) ≤
      ∫ x, (Icc (-2:ℝ) 2).indicator (fun _ => (1:ℝ)) x+x^2/4 ∂P := by
    apply integral_mono (integrable_const _) (hi.add hj)
    intro x
    by_cases hx : x ∈ Icc (-2:ℝ) 2
    · simp [hx];positivity
    rw [Pi.add_apply,indicator_of_notMem hx]
    simp only [mem_Icc,not_and_or,not_le] at hx
    rcases hx with h|h <;> nlinarith
  rw [integral_const,probReal_univ,one_smul,integral_add hi hj,integral_div] at h
  have he : (∫ x, (Icc (-2:ℝ) 2).indicator (fun _ => (1:ℝ)) x ∂P) =
      P.real (Icc (-2) 2) := integral_indicator_one measurableSet_Icc
  rw [he,show P = gaussianReal 0 1 from rfl,normal_second_eq,NNReal.coe_one] at h
  linarith

theorem gaussian_tail_le {v : ℝ≥0} {r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) :
    (gaussianReal 0 v).real (Ici r) ≤ exp (-(r^2)/(2*v)) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have h := measure_ge_le_exp_mul_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
    r (by positivity : 0 ≤ r/v) (integrable_exp_mul_gaussianReal _)
  rw [mgf_fun_id_gaussianReal,← exp_add] at h
  refine h.trans_eq ?_
  congr 1
  field_simp
  ring

theorem gaussian_two_tails_le {v : ℝ≥0} {r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) :
    (gaussianReal 0 v).real (Icc (-r) r)ᶜ ≤ 2*exp (-(r^2)/(2*v)) := by
  have hs : (Icc (-r) r)ᶜ ⊆ Ici r ∪ (fun x : ℝ => -x) ⁻¹' Ici r := by
    intro x hx
    simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at hx
    simp only [mem_union,mem_preimage,mem_Ici]
    rcases hx with h|h
    · exact Or.inr (by linarith)
    exact Or.inl h.le
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  have he : (gaussianReal 0 v).real ((fun x : ℝ => -x) ⁻¹' Ici r) =
      (gaussianReal 0 v).real (Ici r) := by
    rw [measureReal_def,← Measure.map_apply measurable_neg measurableSet_Ici,
      gaussianReal_map_neg,neg_zero]
    rfl
  rw [he,two_mul]
  exact add_le_add (gaussian_tail_le hv hr) (gaussian_tail_le hv hr)

theorem measureReal_broadMix_le_exp {r : ℝ} (hr : 0 ≤ r) :
    broadMix.real (Icc (-r) r)ᶜ ≤ exp (-(r^2)/80000) := by
  rw [broadMix,halfMixture_mass]
  have he : (Measure.dirac (0:ℝ)).real (Icc (-r) r)ᶜ = 0 := by
    simp [measureReal_def,Measure.dirac_apply',hr]
  rw [he,zero_add]
  have ht := gaussian_two_tails_le (v := 40000) (by norm_num) hr
  norm_num at ht
  linarith

end NonparametricBayes
