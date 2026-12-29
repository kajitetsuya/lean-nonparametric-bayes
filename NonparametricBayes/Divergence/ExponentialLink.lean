/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogOscillation
public import NonparametricBayes.Fractional.RelativePosterior

/-! # The exponential density link, modulo additive constants
GV (2017), Lemma 2.5, p. 17. On the forward side an essential
bound about any shift suffices. The inverse uses pointwise lower
bounds at the two evaluation points only.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X} [SigmaFinite μ]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [SigmaFinite μ] in
/-- Positive finite integral supplies the missing normalizing constant.
The base need not itself have finite mass. -/
theorem isProbabilityMeasure_withDensity_ofReal_exp {f : X → ℝ}
    (hi : Integrable (fun x => Real.exp (f x)) μ)
    (hp : 0 < ∫ x, Real.exp (f x) ∂μ) :
    IsProbabilityMeasure (μ.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (f x - Real.log (∫ y, Real.exp (f y) ∂μ))))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simp_rw [Real.exp_sub,Real.exp_log hp]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (Filter.Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le hp.le),
    integral_div,div_self hp.ne',ENNReal.ofReal_one]

theorem exponential_link {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (hp : P = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x-a))))
    (hq : Q = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (g x-b))))
    {d M : ℝ} (hm : 0 ≤ M) (h : ∀ᵐ x ∂μ, |(f x-g x)-d| ≤ M) :
    hellingerSq P Q ≤ ENNReal.ofReal (M^2/2) ∧
    kl P Q ≤ ENNReal.ofReal (M^2/2) ∧
    (∀ᵐ x ∂P, |llr P Q x| ≤ 2*M) ∧
    ∀ k : ℝ, 0 < k → logMoment P Q k ≤ ENNReal.ofReal ((2*M)^k) := by
  have hf' : Measurable (fun x => Real.exp (f x-a)) := by fun_prop
  have hg' : Measurable (fun x => Real.exp (g x-b)) := by fun_prop
  have ha : P ≪ μ := by rw [hp];exact withDensity_absolutelyContinuous _ _
  have hb : Q ≪ μ := by rw [hq];exact withDensity_absolutelyContinuous _ _
  have hab : P ≪ Q := by
    rw [hq]
    exact absolutelyContinuous_withDensity_ofReal_of_positive_density ha hg'
        (Filter.Eventually.of_forall fun _ => Real.exp_pos _)
  have hba : Q ≪ P := by
    rw [hp]
    exact absolutelyContinuous_withDensity_ofReal_of_positive_density hb hf'
        (Filter.Eventually.of_forall fun _ => Real.exp_pos _)
  have hfq : P.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (Real.exp (f x-a)) := by
    rw [hp]
    exact Measure.rnDeriv_withDensity μ hf'.ennreal_ofReal
  have hgq : Q.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (Real.exp (g x-b)) := by
    rw [hq]
    exact Measure.rnDeriv_withDensity μ hg'.ennreal_ofReal
  refine log_oscillation hab hba (c := d-a+b) hm ?_
  filter_upwards [ha.ae_le h,ha.ae_le hfq,ha.ae_le hgq,hab.ae_le (Measure.rnDeriv_eq_div ha hb)]
    with x hx h1 h2 he
  simp only [llr_def]
  rw [he,h1,h2,ENNReal.toReal_div,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,show f x-a-(g x-b)-(d-a+b) = f x-g x-d by ring]
  exact hx

theorem log_gap_le {r p q E : ℝ} (hr : 0 < r) (hp : r ≤ p) (hq : r ≤ q)
    (h : |p-q| ≤ E) : |Real.log p - Real.log q| ≤ E/r := by
  have hp' := hr.trans_le hp
  have hq' := hr.trans_le hq
  have he := (abs_nonneg _).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  rw [Real.log_div hp'.ne' hq'.ne'] at h1
  rw [Real.log_div hq'.ne' hp'.ne'] at h2
  have h3 : p/q - 1 ≤ E/r := by
    rw [sub_le_iff_le_add,div_le_iff₀ hq']
    have hv := mul_le_mul_of_nonneg_left hq (div_nonneg he hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at hv
    linarith
  have h4 : q/p - 1 ≤ E/r := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp']
    have hv := mul_le_mul_of_nonneg_left hp (div_nonneg he hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at hv
    linarith
  exact abs_le.mpr ⟨by linarith, h1.trans h3⟩

omit [MeasurableSpace X] in
theorem exponential_link_inverse_le {f g : X → ℝ} {x y : X} {r E a b : ℝ}
    (hr : 0 < r)
    (h : ∀ z ∈ ({x,y} : Set X), r ≤ Real.exp (f z-a) ∧ r ≤ Real.exp (g z-b) ∧
      |Real.exp (f z-a) - Real.exp (g z-b)| ≤ E) :
    |(f x-g x)-(f y-g y)| ≤ 2*(E/r) := by
  have ht (z) (hz : z ∈ ({x,y} : Set X)) : |(f z-a)-(g z-b)| ≤ E/r := by
    obtain ⟨h1,h2,h3⟩ := h z hz
    simpa only [Real.log_exp] using log_gap_le hr h1 h2 h3
  have h1 := ht x (by simp)
  have h2 := ht y (by simp)
  rw [show f x-g x-(f y-g y) = (f x-a-(g x-b))-(f y-a-(g y-b)) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end NonparametricBayes
