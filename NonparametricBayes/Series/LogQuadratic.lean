/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.ExponentialLink
public import NonparametricBayes.Hellinger.Domination

/-! # Information and L² bounds for log densities
GV (2017), Lemmas 9.3–9.4, pp. 235–236.
The forward comparison allows an arbitrary constant offset.
For the reverse comparison only a lower density bound is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem exponential_quadratic {z M : ℝ} (h : |z| ≤ M) :
    z + exp (-z) ≤ 1 + exp M * z^2 := by
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (exp_pos (-z)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hp
  have hu := Real.add_one_le_exp (-z)
  rcases le_total 0 z with hn|hn
  · nlinarith [Real.one_le_exp (show 0 ≤ M from (abs_nonneg _).trans h),
      mul_le_mul_of_nonneg_left hu hn,
      mul_le_mul_of_nonneg_right (Real.one_le_exp ((abs_nonneg _).trans h)) (sq_nonneg z)]
  have he := Real.exp_le_exp.mpr ((neg_le_abs _).trans h)
  nlinarith [mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hn),
    mul_le_mul_of_nonneg_right he (sq_nonneg z)]

variable {X : Type*} [MeasurableSpace X] {P Q μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem kl_le_shifted_square (ha : P ≪ Q) (hb : Q ≪ P)
    {g : X → ℝ} (hg : Measurable g) {c M : ℝ}
    (he : ∀ᵐ x ∂P, llr P Q x = g x + c)
    (h : ∀ᵐ x ∂P, |g x| ≤ M) :
    FiniteKL P Q ∧ kl P Q ≤ ENNReal.ofReal (exp M) * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂P := by
  have hi := Integrable.of_bound hg.aestronglyMeasurable M
    (h.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  have hj : Integrable (fun x => g x ^ 2) P := by
    refine Integrable.of_bound (hg.aestronglyMeasurable.pow 2) (M^2) ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hu : Integrable (llr P Q) P := (hi.add (integrable_const c)).congr (he.mono fun _ hx => hx.symm)
  have hf : FiniteKL P Q := lt_top_iff_ne_top.mpr (InformationTheory.klDiv_ne_top_iff.mpr ⟨ha,hu⟩)
  have hv : Integrable (fun x => (Q.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
  have hi' := integral_mono_ae (hu.add (hv.const_mul (exp c)))
    ((integrable_const (1+c)).add (hj.const_mul (exp M))) (by
      filter_upwards [he,h,exp_neg_llr ha] with x hx hx' hr
      simp only [Pi.add_apply]
      change llr P Q x + exp c*(Q.rnDeriv P x).toReal ≤ 1+c+exp M*g x^2
      rw [← show exp (-llr P Q x) = _ from hr,← exp_add,hx,show c + -(g x+c) = -g x by ring]
      linarith [exponential_quadratic hx'])
  simp only [Pi.add_apply] at hi'
  rw [integral_add hu (hv.const_mul _),integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,Measure.integral_toReal_rnDeriv hb,integral_const,
    probReal_univ,probReal_univ,one_smul,mul_one] at hi'
  refine ⟨hf,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_toReal hf.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [kl_toReal_eq_integral_llr _ _ hf]
  linarith [Real.add_one_le_exp c]

theorem log_root_lower {a b M : ℝ} (ha : -M ≤ a) (hb : -M ≤ b) :
    (a-b)^2 ≤ 4*exp M*(√(exp a)-√(exp b))^2 := by
  have ht : 0 < √(exp (-M)) := by positivity
  have hu := log_gap_le ht (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr ha))
    (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hb)) (le_refl _)
  rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),Real.log_exp,Real.log_exp] at hu
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,div_pow,sq_abs,Real.sq_sqrt (exp_pos _).le,exp_neg,div_inv_eq_mul] at hh
  linarith

theorem log_density_lower [SigmaFinite μ] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hp : P = μ.withDensity (fun x => ENNReal.ofReal (exp (f x))))
    (hq : Q = μ.withDensity (fun x => ENNReal.ofReal (exp (g x))))
    {M : ℝ} (h : ∀ᵐ x ∂μ, -M ≤ f x ∧ -M ≤ g x) :
    (∫⁻ x, ENNReal.ofReal ((f x-g x)^2) ∂μ) ≤
      ENNReal.ofReal (4*exp M) * hellingerSq P Q := by
  have ha : P ≪ μ := by rw [hp];exact withDensity_absolutelyContinuous _ _
  have hb : Q ≪ μ := by rw [hq];exact withDensity_absolutelyContinuous _ _
  have he : P.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (exp (f x)) := by
    rw [hp]; exact Measure.rnDeriv_withDensity _ hf.exp.ennreal_ofReal
  have hu : Q.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (exp (g x)) := by
    rw [hq]; exact Measure.rnDeriv_withDensity _ hg.exp.ennreal_ofReal
  rw [hellingerSq_eq_lintegral_of_dominated ha hb,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h,he,hu] with x hx hp' hq'
  simp only [hp',hq',ENNReal.toReal_ofReal (exp_pos _).le]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (log_root_lower hx.1 hx.2)

end NonparametricBayes
