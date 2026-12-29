/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LogQuadratic

/-! # A shifted log-density bound under the base measure
GV (2017), §9.1, pp. 234–236. Use a parameter-dependent
constant before squaring the difference. The normalizing
constant of an exponential family can be removed this way.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]

theorem finiteKL_and_kl_le_ofReal_exp {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hp : P = μ.withDensity (fun x => ENNReal.ofReal (exp (f x))))
    (hq : Q = μ.withDensity (fun x => ENNReal.ofReal (exp (g x))))
    {c M B : ℝ} (hu : ∀ᵐ x ∂μ, f x ≤ M) (h : ∀ᵐ x ∂μ, |f x-g x-c| ≤ B) :
    FiniteKL P Q ∧ kl P Q ≤
      ENNReal.ofReal (exp (M+B)) * ∫⁻ x, ENNReal.ofReal ((f x-g x-c)^2) ∂μ := by
  have ha : P ≪ μ := by rw [hp];exact withDensity_absolutelyContinuous _ _
  have hb : Q ≪ μ := by rw [hq];exact withDensity_absolutelyContinuous _ _
  have h1 : P ≪ Q := by
    rw [hq]
    exact absolutelyContinuous_withDensity_ofReal_of_positive_density ha hg.exp
        (Filter.Eventually.of_forall fun _ => exp_pos _)
  have h2 : Q ≪ P := by
    rw [hp]
    exact absolutelyContinuous_withDensity_ofReal_of_positive_density hb hf.exp
        (Filter.Eventually.of_forall fun _ => exp_pos _)
  have he : P.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (exp (f x)) := by
    rw [hp]; exact Measure.rnDeriv_withDensity _ hf.exp.ennreal_ofReal
  have hv : Q.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (exp (g x)) := by
    rw [hq]; exact Measure.rnDeriv_withDensity _ hg.exp.ennreal_ofReal
  have hl : ∀ᵐ x ∂P, llr P Q x = (f x-g x-c)+c := by
    filter_upwards [ha.ae_le he, ha.ae_le hv,
      h1.ae_le (Measure.rnDeriv_eq_div ha hb)] with x hp' hq' hx
    simp only [llr_def]
    rw [hx,hp',hq',ENNReal.toReal_div,ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal (exp_pos _).le,log_div (exp_pos _).ne' (exp_pos _).ne',
      log_exp,log_exp,sub_add_cancel]
  have hm : Measurable (fun x => f x-g x-c) := by fun_prop
  obtain ⟨ht,hk⟩ := finiteKL_and_kl_le h1 h2 hm hl (ha.ae_le h)
  refine ⟨ht,hk.trans ?_⟩
  rw [hp,lintegral_withDensity_eq_lintegral_mul _
    (f := fun x => ENNReal.ofReal (exp (f x))) hf.exp.ennreal_ofReal
    (g := fun x => ENNReal.ofReal ((f x-g x-c)^2)) (by fun_prop),
    add_comm M B,exp_add,ENNReal.ofReal_mul (exp_pos _).le,mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (exp M)) _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_mono_ae (hu.mono fun x hx =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx)) le_rfl))

end NonparametricBayes
