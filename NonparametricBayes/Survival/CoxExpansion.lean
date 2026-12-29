/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardLaplace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # An exact expansion of the log likelihood of the Cox model
Ning and Castillo, arXiv:2205.12489v3, (2), (7), (14), and (15), pp. 7–12 of the PDF. The regression vector θ moves by -s a and the baseline hazard rate is multiplied by exp(-s g). For each observation, the hazard rate exp⟨θ,z⟩ λ is then multiplied by exp(-s(⟨a,z⟩+g)). The change of the log likelihood is the score, minus the scaled integral of the difference of the hazard rates, plus a nonnegative term of the second order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.CoxExpansion
open HazardExpansion HazardLaplace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The factor of the hazard rate for a covariate. -/
def link (θ z : V) : ℝ := Real.exp (inner ℝ θ z)

/-- The log likelihood for times, failure indicators, and covariates. -/
def coxLik (ν : Measure ℝ) (d : Fin n → ℝ × Bool × V) (θ : V) (l : ℝ → ℝ) : ℝ := ∑ i, ((if (d i).2.1 = true then inner ℝ θ (d i).2.2+Real.log (l (d i).1) else 0)-link θ (d i).2.2*∫ x in Iic (d i).1, l x ∂ν)

/-- The direction as a function of the time and the covariate. -/
def joint (a : V) (g : ℝ → ℝ) (z : V) (x : ℝ) : ℝ := inner ℝ a z+g x

/-- The score W_n(a,g). -/
def coxScore (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (d : Fin n → ℝ × Bool × V) (a : V) (g : ℝ → ℝ) : ℝ :=
  (∑ i, ((if (d i).2.1 = true then joint a g (d i).2.2 (d i).1 else 0)-link θ₀ (d i).2.2*∫ x in Iic (d i).1, l₀ x*joint a g (d i).2.2 x ∂ν))/√(n : ℝ)

/-- The average over the observations of the integrals of a function up to the observed times. -/
def riskMean (ν : Measure ℝ) (d : Fin n → ℝ × Bool × V) (f : V → ℝ → ℝ) : ℝ := (∑ i, ∫ x in Iic (d i).1, f (d i).2.2 x ∂ν)/n

variable {ν : Measure ℝ} {d : Fin n → ℝ × Bool × V} {θ θ₀ a : V} {l l₀ g : ℝ → ℝ} {B : ℝ}

theorem link_pos (θ z : V) : 0 < link θ z := Real.exp_pos _

theorem measurable_joint (hg : Measurable g) (a z : V) : Measurable (joint a g z) := measurable_const.add hg

theorem abs_joint_le (hB : ∀ x, |g x| ≤ B) (a z : V) (x : ℝ) : |joint a g z x| ≤ ‖a‖*‖z‖+B :=
    (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm a z) (hB x))

/-- The expansion for one observation. -/
theorem observation_eq (hl : Integrable l ν) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ ν)
    (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (s y : ℝ) (b : Bool) (z : V) :
    ((if b = true then inner ℝ θ z+Real.log (l y) else 0)-link θ z*∫ x in Iic y, l x ∂ν)-((if b = true then inner ℝ (θ-s • a) z+Real.log (tilt l g s y) else 0)-link (θ-s • a) z*∫ x in Iic y, tilt l g s x ∂ν) =
      s*((if b = true then joint a g z y else 0)-link θ₀ z*∫ x in Iic y, l₀ x*joint a g z x ∂ν)-s*(∫ x in Iic y, (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x ∂ν)+∫ x in Iic y, link θ z*l x*rest (s*joint a g z x) ∂ν := by
  have mj := measurable_joint hg a z
  have bj := abs_joint_le hB a z
  have i₀ : Integrable l (ν.restrict (Iic y)) := hl.restrict
  have i₁ : Integrable (fun x => l x*joint a g z x) (ν.restrict (Iic y)) := integrable_mul i₀ mj bj
  have i₂ : Integrable (fun x => l₀ x*joint a g z x) (ν.restrict (Iic y)) := integrable_mul hl₀.restrict mj bj
  have i₃ : Integrable (tilt l (joint a g z) s) (ν.restrict (Iic y)) := integrable_tilt i₀ mj bj s
  have e₁ : link (θ-s • a) z*∫ x in Iic y, tilt l g s x ∂ν = link θ z*∫ x in Iic y, tilt l (joint a g z) s x ∂ν := by
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change Real.exp (inner ℝ (θ-s • a) z)*(l x*Real.exp (-(s*g x))) = Real.exp (inner ℝ θ z)*(l x*Real.exp (-(s*(inner ℝ a z+g x))))
    have h₁ : Real.exp (inner ℝ (θ-s • a) z)*Real.exp (-(s*g x)) = Real.exp (inner ℝ θ z)*Real.exp (-(s*(inner ℝ a z+g x))) := by
      rw [← Real.exp_add,← Real.exp_add,inner_sub_left,real_inner_smul_left]
      congr 1
      ring
    linear_combination l x*h₁
  have e₂ : ∫ x in Iic y, link θ z*l x*rest (s*joint a g z x) ∂ν = link θ z*(∫ x in Iic y, tilt l (joint a g z) s x ∂ν)-link θ z*(∫ x in Iic y, l x ∂ν)+s*(link θ z*∫ x in Iic y, l x*joint a g z x ∂ν) := by
    have h₁ : ∫ x in Iic y, link θ z*l x*rest (s*joint a g z x) ∂ν = ∫ x in Iic y, link θ z*((tilt l (joint a g z) s x-l x)+s*(l x*joint a g z x)) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change link θ z*l x*(Real.exp (-(s*joint a g z x))-1+s*joint a g z x) = link θ z*((l x*Real.exp (-(s*joint a g z x))-l x)+s*(l x*joint a g z x))
      ring
    have j₁ : Integrable (fun x => tilt l (joint a g z) s x-l x) (ν.restrict (Iic y)) := i₃.sub i₀
    rw [h₁,integral_const_mul,integral_add j₁ (i₁.const_mul s),integral_sub i₃ i₀,integral_const_mul]
    ring
  have e₃ : ∫ x in Iic y, (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x ∂ν = link θ z*(∫ x in Iic y, l x*joint a g z x ∂ν)-link θ₀ z*∫ x in Iic y, l₀ x*joint a g z x ∂ν := by
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (i₁.const_mul _) (i₂.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x = link θ z*(l x*joint a g z x)-link θ₀ z*(l₀ x*joint a g z x)
    ring
  have e₄ : (if b = true then inner ℝ (θ-s • a) z+Real.log (tilt l g s y) else 0) = (if b = true then inner ℝ θ z+Real.log (l y) else 0)-s*(if b = true then joint a g z y else 0) := by
    split_ifs
    · rw [tilt,Real.log_mul (hp _).ne' (Real.exp_ne_zero _),Real.log_exp,inner_sub_left,real_inner_smul_left,joint]
      ring
    · ring
  rw [e₁,e₂,e₃,e₄]
  ring

/-- The exact expansion of the log likelihood of the Cox model. -/
theorem coxLik_sub_coxLik_eq_coxScore (hn : 0 < n) (hl : Integrable l ν) (hp : ∀ x, 0 < l x)
    (hl₀ : Integrable l₀ ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (t : ℝ) :
    coxLik ν d θ l-coxLik ν d (θ-(t/√(n : ℝ)) • a) (tilt l g (t/√(n : ℝ))) = t*coxScore ν θ₀ l₀ d a g-t*√(n : ℝ)*riskMean ν d (fun z x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x)+n*riskMean ν d (fun z x => link θ z*l x*rest (t/√(n : ℝ)*joint a g z x)) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hq : √(n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [coxLik,coxLik,← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => observation_eq (θ := θ) (θ₀ := θ₀) (a := a) hl hp hl₀ hg hB
        (t/√(n : ℝ)) (d i).1 (d i).2.1 (d i).2.2,Finset.sum_add_distrib,Finset.sum_sub_distrib,←
          Finset.mul_sum,← Finset.mul_sum]
  have e₁ (S : ℝ) : t*√(n : ℝ)*(S/n) = t/√(n : ℝ)*S := by
    have h₁ : t*√(n : ℝ)*(S/n)*√(n : ℝ) = t*S := by
      rw [show t*√(n : ℝ)*(S/n)*√(n : ℝ) = t*(√(n : ℝ)^2*(S/n)) by ring,hq,mul_div_cancel₀ _ hn']
    rw [div_mul_eq_mul_div,eq_div_iff hr.ne',h₁]
  have e₂ (S : ℝ) : (n : ℝ)*(S/n) = S := by field_simp
  rw [coxScore,riskMean,riskMean,e₁,e₂]
  ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- A bound for the average from a bound for the integrands. -/
theorem riskMean_le (hn : 0 < n) {f : V → ℝ → ℝ} {F : ℝ → ℝ} (hF : Integrable F ν) (h : ∀ i x, |f (d i).2.2 x| ≤ F x) : |riskMean ν d f| ≤ ∫ x, F x ∂ν := by
  have hF₀ (i : Fin n) (x : ℝ) : 0 ≤ F x := (abs_nonneg _).trans (h i x)
  have hI (i : Fin n) : |∫ x in Iic (d i).1, f (d i).2.2 x ∂ν| ≤ ∫ x, F x ∂ν :=
    (norm_integral_le_of_norm_le (f := f (d i).2.2) hF.restrict (Filter.Eventually.of_forall (h i))).trans (setIntegral_le_integral hF (Filter.Eventually.of_forall (hF₀ i)))
  rw [riskMean,abs_div,Nat.abs_cast,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hI i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end NonparametricBayes.CoxExpansion
end
