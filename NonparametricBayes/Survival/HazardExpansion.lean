/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential

/-! # An exact expansion of the log likelihood for right censored data
Castillo and van der Pas, arXiv:2005.02889v3, (18) and Section 8.3, pp. 20–23 of the PDF. A hazard rate λ with respect to a time measure ν is multiplied by exp(-t h/√n). The change of the log likelihood is t W_n(h), minus the scaled integral of (λ-λ₀)h against the fraction at risk, plus a nonnegative term of the second order. The only random remainder is then the error of the fraction at risk, so no entropy bounds over classes of hazards are necessary. This replaces Lemmas 22–24 of the paper.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.HazardExpansion

variable {n : ℕ}

/-- The log likelihood of a hazard rate for times and failure indicators. -/
def logLik (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (l : ℝ → ℝ) : ℝ := ∑ i, ((if (d i).2 = true then Real.log (l (d i).1) else 0)-∫ x in Iic (d i).1, l x ∂ν)

/-- The hazard rate multiplied by exp(-s h). -/
def tilt (l h : ℝ → ℝ) (s x : ℝ) : ℝ := l x*Real.exp (-(s*h x))

/-- The fraction at risk at time x. -/
def atRisk (d : Fin n → ℝ × Bool) (x : ℝ) : ℝ := (∑ i, if x ≤ (d i).1 then 1 else 0)/n

/-- The score W_n(h) at the hazard rate l₀. -/
def scoreAt (ν : Measure ℝ) (l₀ : ℝ → ℝ) (d : Fin n → ℝ × Bool) (h : ℝ → ℝ) : ℝ := (∑ i, ((if (d i).2 = true then h (d i).1 else 0)-∫ x in Iic (d i).1, l₀ x*h x ∂ν))/√(n : ℝ)

/-- The remainder exp(-u)-1+u. -/
def rest (u : ℝ) : ℝ := Real.exp (-u)-1+u

theorem rest_nonneg (u : ℝ) : 0 ≤ rest u := by
  have := Real.add_one_le_exp (-u)
  unfold rest
  linarith

theorem rest_le (u : ℝ) : rest u ≤ u^2*Real.exp |u| := by
  have h₁ := Real.abs_exp_sub_one_sub_id_le (x := -u)
  by_cases hu : |u| ≤ 1
  · have h₂ := h₁ (by rwa [abs_neg])
    have h₃ : rest u = Real.exp (-u)-1-(-u) := by unfold rest; ring
    rw [h₃]
    refine (le_abs_self _).trans (h₂.trans ?_)
    rw [neg_sq]
    exact le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (abs_nonneg u))
  · have hu := not_le.mp hu
    have h₂ : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr ((neg_le_abs u))
    have h₃ : |u|+1 ≤ Real.exp |u| := Real.add_one_le_exp _
    have h₄ := le_abs_self u
    have h₅ : (1 : ℝ) ≤ u^2 := by rw [← sq_abs]; nlinarith
    by_cases hs : 0 ≤ u
    · have h₆ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h₇ := le_mul_of_one_le_left (Real.exp_nonneg |u|) h₅
      unfold rest
      linarith
    · have h₇ := le_mul_of_one_le_left (Real.exp_nonneg |u|) h₅
      unfold rest
      linarith

variable {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {l l₀ h : ℝ → ℝ} {s B : ℝ}

theorem atRisk_nonneg (d : Fin n → ℝ × Bool) (x : ℝ) : 0 ≤ atRisk d x := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg n)
  split_ifs <;> norm_num

theorem atRisk_le (d : Fin n → ℝ × Bool) (x : ℝ) : atRisk d x ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  calc ∑ i, (if x ≤ (d i).1 then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = n := by simp

theorem measurable_atRisk (d : Fin n → ℝ × Bool) : Measurable (atRisk d) := by
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- The sum of the integrals up to the observed times is an integral against the number at risk. -/
theorem sum_integral (hf : Integrable l ν) (hn : 0 < n) : ∑ i, ∫ x in Iic (d i).1, l x ∂ν = n*∫ x, l x*atRisk d x ∂ν := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h₁ (i : Fin n) : ∫ x in Iic (d i).1, l x ∂ν = ∫ x, (Iic (d i).1).indicator l x ∂ν := (integral_indicator measurableSet_Iic).symm
  simp only [h₁]
  rw [← integral_finsetSum _ fun i _ => hf.indicator measurableSet_Iic,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ∑ i, (Iic (d i).1).indicator l x = n*(l x*atRisk d x)
  have h₂ (i : Fin n) : (Iic (d i).1).indicator l x = l x*(if x ≤ (d i).1 then 1 else 0) := by
    by_cases hx : x ≤ (d i).1
    · rw [indicator_of_mem (s := Iic (d i).1) hx,ite_eq_left hx,mul_one]
    · rw [indicator_of_notMem (s := Iic (d i).1) hx,ite_eq_right hx,mul_zero]
  simp only [h₂]
  rw [← Finset.mul_sum,atRisk]
  field_simp

theorem integrable_mul (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) : Integrable (fun x => l x*h x) ν :=
  hl.mul_bdd (c := B) hh.aestronglyMeasurable (Filter.Eventually.of_forall hB)

theorem integrable_tilt (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (s : ℝ) : Integrable (tilt l h s) ν := by
  refine hl.mul_bdd (c := Real.exp (abs s*B)) (Real.measurable_exp.comp (hh.const_mul s).neg).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  change ‖Real.exp (-(s*h x))‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg s)

/-- The exact expansion of the log likelihood. -/
theorem logLik_sub_logLik_eq_scoreAt (hn : 0 < n) (hl : Integrable l ν) (hp : ∀ x, 0 < l x)
    (hl₀ : Integrable l₀ ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (t : ℝ) :
    logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ))) = t*scoreAt ν l₀ d h-t*√(n : ℝ)*∫ x, (l x-l₀ x)*h x*atRisk d x ∂ν+n*∫ x, l x*rest (t/√(n : ℝ)*h x)*atRisk d x ∂ν := by
  set s : ℝ := t/√(n : ℝ)
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hq : √(n : ℝ)*√(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hi {f : ℝ → ℝ} (hf : Integrable f ν) : Integrable (fun x => f x*atRisk d x) ν := integrable_mul (B := 1) hf (measurable_atRisk d) fun x => by
    rw [abs_of_nonneg (atRisk_nonneg d x)]
    exact atRisk_le d x
  have i₁ := integrable_mul hl hh hB
  have i₂ := integrable_mul hl₀ hh hB
  have i₃ := integrable_tilt hl hh hB s
  have e₁ (i : Fin n) : (if (d i).2 = true then Real.log (tilt l h s (d i).1) else 0) = (if (d i).2 = true then Real.log (l (d i).1) else 0)-s*(if (d i).2 = true then h (d i).1 else 0) := by
    split_ifs
    · rw [tilt,Real.log_mul (hp _).ne' (Real.exp_ne_zero _),Real.log_exp]
      ring
    · ring
  have j₁ : Integrable (fun x => tilt l h s x*atRisk d x-l x*atRisk d x) ν := (hi i₃).sub (hi hl)
  have e₂ : ∫ x, l x*rest (s*h x)*atRisk d x ∂ν = ∫ x, tilt l h s x*atRisk d x ∂ν-∫ x, l x*atRisk d x ∂ν+s*∫ x, l x*h x*atRisk d x ∂ν := by
    rw [← integral_const_mul,← integral_sub (hi i₃) (hi hl),← integral_add j₁ ((hi i₁).const_mul s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change l x*rest (s*h x)*atRisk d x = l x*Real.exp (-(s*h x))*atRisk d x-l x*atRisk d x+s*(l x*h x*atRisk d x)
    unfold rest
    ring
  have e₃ : ∫ x, (l x-l₀ x)*h x*atRisk d x ∂ν = ∫ x, l x*h x*atRisk d x ∂ν-∫ x, l₀ x*h x*atRisk d x ∂ν := by
    rw [← integral_sub (hi i₁) (hi i₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (l x-l₀ x)*h x*atRisk d x = l x*h x*atRisk d x-l₀ x*h x*atRisk d x
    ring
  have hts : t = s*√(n : ℝ) := (div_mul_cancel₀ t hr.ne').symm
  have e₄ : t*scoreAt ν l₀ d h = s*(∑ i, (if (d i).2 = true then h (d i).1 else 0))-s*(n*∫ x, l₀ x*h x*atRisk d x ∂ν) := by
    rw [scoreAt,Finset.sum_sub_distrib,sum_integral i₂ hn]
    rw [← mul_sub]
    change _ = t/√(n : ℝ)*_
    ring
  rw [e₄,e₃,e₂,logLik,logLik,Finset.sum_sub_distrib,Finset.sum_sub_distrib,sum_integral hl hn,sum_integral i₃ hn]
  simp only [e₁]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have h₁ : t*√(n : ℝ) = s*n := by rw [hts,mul_assoc,hq]
  rw [h₁]
  ring

/-- An upper bound for the centered linear functional on one hazard rate. The set of hazard rates enters only through ∫|l-l₀||h| and ∫l h². -/
theorem functional_le (hn : 0 < n) (hl : Integrable l ν) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) {m : ℝ → ℝ} (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1) {δ : ℝ} (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (t : ℝ) :
    t*√(n : ℝ)*∫ x, (l x-l₀ x)*h x*m x ∂ν+logLik ν d l ≤ logLik ν d (tilt l h (t/√(n : ℝ)))+t*scoreAt ν l₀ d h+abs t*δ*∫ x, abs (l x-l₀ x)*abs (h x) ∂ν+t^2*Real.exp (abs t*B/√(n : ℝ))*∫ x, l x*h x^2 ∂ν := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hq : √(n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hg : ∀ x, |atRisk d x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (atRisk_nonneg d x)]
    exact atRisk_le d x
  have i₁ : Integrable (fun x => (l x-l₀ x)*h x) ν := integrable_mul (hl.sub hl₀) hh hB
  have i₂ : Integrable (fun x => l x*h x^2) ν := integrable_mul (B := B^2) hl (hh.pow_const 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have h₁ : ∫ x, (l x-l₀ x)*h x*m x ∂ν-∫ x, (l x-l₀ x)*h x*atRisk d x ∂ν = ∫ x, (l x-l₀ x)*h x*(m x-atRisk d x) ∂ν := by
    rw [← integral_sub (integrable_mul i₁ hm hm₁) (integrable_mul i₁ (measurable_atRisk d) hg)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (l x-l₀ x)*h x*m x-(l x-l₀ x)*h x*atRisk d x = _
    ring
  have h₂ : |√(n : ℝ)*∫ x, (l x-l₀ x)*h x*(m x-atRisk d x) ∂ν| ≤ δ*∫ x, abs (l x-l₀ x)*abs (h x) ∂ν := by
    rw [← integral_const_mul,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => √(n : ℝ)*((l x-l₀ x)*h x*(m x-atRisk d x))) (Integrable.const_mul (i₁.abs.congr (Filter.Eventually.of_forall fun x => abs_mul _ _)) δ) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos hr,abs_sub_comm (m x)]
    calc √(n : ℝ)*(abs (l x-l₀ x)*abs (h x)*abs (atRisk d x-m x)) = √(n : ℝ)*abs (atRisk d x-m x)*(abs (l x-l₀ x)*abs (h x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hd x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₃ : (n : ℝ)*∫ x, l x*rest (t/√(n : ℝ)*h x)*atRisk d x ∂ν ≤ t^2*Real.exp (abs t*B/√(n : ℝ))*∫ x, l x*h x^2 ∂ν := by
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (mul_nonneg (hp x).le (rest_nonneg _)) (atRisk_nonneg d x))) (i₂.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    change (n : ℝ)*(l x*rest (t/√(n : ℝ)*h x)*atRisk d x) ≤ t^2*Real.exp (abs t*B/√(n : ℝ))*(l x*h x^2)
    have h₄ : |t/√(n : ℝ)*h x| ≤ abs t*B/√(n : ℝ) := by
      rw [abs_mul,abs_div,abs_of_pos hr,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)) hr.le
    have h₅ : rest (t/√(n : ℝ)*h x) ≤ (t/√(n : ℝ)*h x)^2*Real.exp (abs t*B/√(n : ℝ)) := (rest_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₄) (sq_nonneg _))
    calc (n : ℝ)*(l x*rest (t/√(n : ℝ)*h x)*atRisk d x) ≤ n*(l x*((t/√(n : ℝ)*h x)^2*Real.exp (abs t*B/√(n : ℝ)))*1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h₅ (hp x).le) (atRisk_le d x) (atRisk_nonneg d x) ?_) (Nat.cast_nonneg n)
          exact mul_nonneg (hp x).le (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ = _ := by
          rw [mul_pow,div_pow,hq]
          field_simp
  have h₄ := logLik_sub_logLik_eq_scoreAt (d := d) hn hl hp hl₀ hh hB t
  have h₅ : t*(√(n : ℝ)*∫ x, (l x-l₀ x)*h x*(m x-atRisk d x) ∂ν) ≤ abs t*(δ*∫ x, abs (l x-l₀ x)*abs (h x) ∂ν) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg t)
  rw [← h₁] at h₅
  nlinarith

end NonparametricBayes.HazardExpansion
end
