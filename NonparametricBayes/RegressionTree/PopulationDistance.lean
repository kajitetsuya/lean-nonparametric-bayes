/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.FittedRisk
public import NonparametricBayes.GaussianProcess.DesignComparison

/-! # Converting Hellinger separation to population regression loss
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4, PDF p. 35. Use a bounded signal difference on
the tested sieve. The comparator and the cell diameters need
no uniform lower density for the covariate law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open Hellinger

variable {s t a b M : ℝ}

theorem mean_separation_le (x y : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ b) (ht' : t ≤ b) (hM : |x-y| ≤ M) :
    (x-y)^2 ≤ (4*b^2+M^2) * normalScaleDistance x y s t := by
  let u := (x-y)^2
  let v := 4*(s^2+t^2)
  have hv : 0 < v := by unfold v;positivity
  have hu : 0 ≤ u := sq_nonneg _
  have hh := affinity_eq_normalOverlap x y (designVariance_ne hs) (designVariance_ne ht)
  unfold affinity normalOverlap at hh
  change 1 - normalScaleDistance x y s t / 2 =
    √(2 * √(s^2) * √(t^2) / (s^2+t^2)) * exp (-u/v) at hh
  rw [sqrt_sq hs.le,sqrt_sq ht.le] at hh
  have hq : √(2*s*t/(s^2+t^2)) ≤ 1 :=
    sqrt_le_iff.mpr ⟨zero_le_one,(div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (s-t)])⟩
  have he : exp (-u/v)*(v+u) ≤ v := by
    rw [neg_div,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u/v)) hv.le
    rw [mul_add,mul_div_cancel₀ _ hv.ne'] at h
    linarith
  have hn : 0 ≤ normalScaleDistance x y s t := ENNReal.toReal_nonneg
  have h₁ : 1-normalScaleDistance x y s t / 2 ≤ exp (-u/v) := by
    rw [hh]
    exact mul_le_of_le_one_left (exp_pos _).le hq
  have h₂ : v+u ≤ 2*(4*b^2+M^2) := by
    unfold v u
    nlinarith [pow_le_pow_left₀ hs.le hs' 2,pow_le_pow_left₀ ht.le ht' 2,
      pow_le_pow_left₀ (abs_nonneg _) hM 2,sq_abs (x-y),sq_nonneg M]
  change u ≤ _
  linarith [mul_le_mul_of_nonneg_right h₁ (add_nonneg hv.le hu),
    mul_le_mul_of_nonneg_right h₂ hn]

variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {f g : X → ℝ}

theorem bounded_integrable (hf : Measurable f) (hg : Measurable g)
    (hm : ∀ᵐ x ∂G, |f x-g x| ≤ M) : Integrable (fun x => (f x-g x)^2) G := by
  refine (integrable_const (M^2)).mono' (by fun_prop) ?_
  filter_upwards [hm] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem designError_le (hf : Measurable f) (hg : Measurable g)
    (hm : ∀ᵐ x ∂G, |f x-g x| ≤ M) (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ b) (ht' : t ≤ b) :
    designError G f g+(s-t)^2 ≤ (6*b^2+M^2) *
      (hellingerSq (regressionLaw G hf (fixedNoiseVariance s))
        (regressionLaw G hg (fixedNoiseVariance t))).toReal := by
  let H := hellingerSq (regressionLaw G hf (fixedNoiseVariance s))
    (regressionLaw G hg (fixedNoiseVariance t))
  have hv := designVariance_ne hs
  have hw := designVariance_ne ht
  have he : H = ∫⁻ x, ENNReal.ofReal (normalScaleDistance (f x) (g x) s t) ∂G := by
    unfold H regressionLaw
    rw [hellingerSq_eq_lintegral_hellingerSq
        (K := normalKernel hf (measurable_const (a := fixedNoiseVariance s)))
      (L := normalKernel hg (measurable_const (a := fixedNoiseVariance t))) (G := G)
      (ae_of_all _ fun x => absolutelyContinuous_gaussianReal (f x) (g x) hv hw)]
    exact lintegral_congr fun _ => (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _))).symm
  have hh : ENNReal.ofReal (designError G f g+(s-t)^2) ≤ ENNReal.ofReal (6*b^2+M^2)*H := by
    have hi := bounded_integrable hf hg hm
    have hx : designError G f g+(s-t)^2 = ∫ x, (f x-g x)^2+(s-t)^2 ∂G := by
      rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,designError]
    rw [hx,ofReal_integral_eq_lintegral_ofReal (show Integrable
      (fun x => (f x-g x)^2+(s-t)^2) G from hi.add (integrable_const _))
      (ae_of_all _ fun _ => by positivity),he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hm] with x hx'
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h₁ := mean_separation_le (f x) (g x) hs ht hs' ht' hx'
    have h₂ := le_normalScaleDistance (f x) (g x) hs ht hs' ht'
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hT : H ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have hd : 0 ≤ designError G f g := integral_nonneg fun _ => sq_nonneg _
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hu
  exact hu

end NonparametricBayes.RegressionTree
