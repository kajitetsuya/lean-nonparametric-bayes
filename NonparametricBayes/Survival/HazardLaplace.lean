/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardExpansion
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Laplace transforms of linear functionals of a hazard rate
Castillo and van der Pas, arXiv:2005.02889v3, Theorem 2 and Proposition 1, pp. 8 and 24 of the PDF. The prior is any law on a parameter set. On a set of hazard rates close to the true one, the Laplace transform of a centered linear functional under the posterior is the Gaussian one, times a ratio of two integrals of the likelihood. The numerator of the ratio has the hazard rate multiplied by exp(-t h/√n). The conditions (Q) and (T) of the paper control this ratio.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardLaplace
open HazardExpansion

theorem abs_rest_le (u : ℝ) : |rest u-u^2/2| ≤ |u|^3*Real.exp |u| := by
  have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-u : ℝ) : ℂ) 3
  have h₂ : Complex.exp ((-u : ℝ) : ℂ)-∑ m ∈ Finset.range 3, ((-u : ℝ) : ℂ)^m/(m.factorial : ℂ) = ((rest u-u^2/2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,rest,Nat.factorial]
    push_cast
    ring
  rw [h₂,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg] at h₁
  exact h₁

variable {n : ℕ} {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {l l₀ h m : ℝ → ℝ} {B δ : ℝ}

/-- The error of the Gaussian form of the change of the log likelihood. -/
theorem functional_error_le (hn : 0 < n) (hl : Integrable l ν) (hp : ∀ x, 0 < l x)
    (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B)
      (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1) (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (t : ℝ) :
    |t*√(n : ℝ)*∫ x, (l x-l₀ x)*h x*m x ∂ν+logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ)))-t*scoreAt ν l₀ d h-t^2/2*∫ x, l₀ x*h x^2*m x ∂ν| ≤
      abs t*(δ*(B*∫ x, |l x-l₀ x| ∂ν))+abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)*∫ x, l x ∂ν+t^2/2*(B^2*∫ x, |l x-l₀ x| ∂ν+B^2*(δ/√(n : ℝ))*∫ x, l₀ x ∂ν) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hq : √(n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hg : ∀ x, |atRisk d x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (atRisk_nonneg d x)]
    exact atRisk_le d x
  have hh₂ : ∀ x, |h x^2| ≤ B^2 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have i₀ : Integrable (fun x => l x-l₀ x) ν := hl.sub hl₀
  have i₁ : Integrable (fun x => (l x-l₀ x)*h x) ν := integrable_mul i₀ hh hB
  have i₂ : Integrable (fun x => l x*h x^2) ν := integrable_mul hl (hh.pow_const 2) hh₂
  have i₃ : Integrable (fun x => l₀ x*h x^2) ν := integrable_mul hl₀ (hh.pow_const 2) hh₂
  have i₄ : Integrable (fun x => (l x-l₀ x)*h x^2) ν := integrable_mul i₀ (hh.pow_const 2) hh₂
  have hu (x : ℝ) : |t/√(n : ℝ)*h x| ≤ abs t*B/√(n : ℝ) := by
    rw [abs_mul,abs_div,abs_of_pos hr,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)) hr.le
  have m₁ : Measurable fun x => rest (t/√(n : ℝ)*h x) := by
    unfold rest
    exact ((Real.measurable_exp.comp (hh.const_mul (t/√(n : ℝ))).neg).sub_const 1).add (hh.const_mul (t/√(n : ℝ)))
  have hc : ∀ x, |rest (t/√(n : ℝ)*h x)| ≤ (abs t*B/√(n : ℝ))^2*Real.exp (abs t*B/√(n : ℝ)) := fun x => by
    rw [abs_of_nonneg (rest_nonneg _)]
    refine (rest_le _).trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (hu x)) (Real.exp_nonneg _) (sq_nonneg _))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
  have i₅ : Integrable (fun x => l x*rest (t/√(n : ℝ)*h x)*atRisk d x) ν := integrable_mul (integrable_mul hl m₁ hc) (measurable_atRisk d) hg
  have i₆ : Integrable (fun x => l x*h x^2*atRisk d x) ν := integrable_mul i₂ (measurable_atRisk d) hg
  have i₇ : Integrable (fun x => l₀ x*h x^2*atRisk d x) ν := integrable_mul i₃ (measurable_atRisk d) hg
  have i₈ : Integrable (fun x => l₀ x*h x^2*m x) ν := integrable_mul i₃ hm hm₁
  -- the linear term
  have a₁ : |√(n : ℝ)*(∫ x, (l x-l₀ x)*h x*m x ∂ν-∫ x, (l x-l₀ x)*h x*atRisk d x ∂ν)| ≤ δ*(B*∫ x, |l x-l₀ x| ∂ν) := by
    rw [← integral_sub (integrable_mul i₁ hm hm₁) (integrable_mul i₁ (measurable_atRisk d) hg),← integral_const_mul,← integral_const_mul,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => √(n : ℝ)*((l x-l₀ x)*h x*m x-(l x-l₀ x)*h x*atRisk d x)) ((i₀.abs.const_mul B).const_mul δ) (Filter.Eventually.of_forall fun x => ?_)
    have e : √(n : ℝ)*((l x-l₀ x)*h x*m x-(l x-l₀ x)*h x*atRisk d x) = (l x-l₀ x)*h x*(√(n : ℝ)*(m x-atRisk d x)) := by ring
    rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos hr,abs_sub_comm (m x)]
    calc abs (l x-l₀ x)*abs (h x)*(√(n : ℝ)*abs (atRisk d x-m x)) ≤ abs (l x-l₀ x)*B*δ := mul_le_mul (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)) (hd x) (mul_nonneg hr.le (abs_nonneg _)) (mul_nonneg (abs_nonneg _) hB₀)
      _ = _ := by ring
  -- the term of the third order
  have a₂ : |n*∫ x, l x*rest (t/√(n : ℝ)*h x)*atRisk d x ∂ν-t^2/2*∫ x, l x*h x^2*atRisk d x ∂ν| ≤ abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)*∫ x, l x ∂ν := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_sub (i₅.const_mul _) (i₆.const_mul _)]
    refine norm_integral_le_of_norm_le (f := fun x => n*(l x*rest (t/√(n : ℝ)*h x)*atRisk d x)-t^2/2*(l x*h x^2*atRisk d x)) (hl.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have e : n*(l x*rest (t/√(n : ℝ)*h x)*atRisk d x)-t^2/2*(l x*h x^2*atRisk d x) = l x*atRisk d x*(n*(rest (t/√(n : ℝ)*h x)-(t/√(n : ℝ)*h x)^2/2)) := by
      rw [mul_pow,div_pow,hq]
      field_simp
    rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (hp x),Nat.abs_cast]
    have h₁ : n*|rest (t/√(n : ℝ)*h x)-(t/√(n : ℝ)*h x)^2/2| ≤ abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ) := by
      calc n*|rest (t/√(n : ℝ)*h x)-(t/√(n : ℝ)*h x)^2/2| ≤ n*((abs t*B/√(n : ℝ))^3*Real.exp (abs t*B/√(n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
                ((abs_rest_le _).trans
                  (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu x) 3)
                    (Real.exp_le_exp.mpr (hu x)) (Real.exp_nonneg _) ?_)) (Nat.cast_nonneg n)
            exact pow_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hB₀) hr.le) 3
        _ = √(n : ℝ)^2*((abs t*B/√(n : ℝ))^3*Real.exp (abs t*B/√(n : ℝ))) := by rw [hq]
        _ = _ := by field_simp
    calc l x*abs (atRisk d x)*(n*|rest (t/√(n : ℝ)*h x)-(t/√(n : ℝ)*h x)^2/2|) ≤ l x*1*(abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg x) (hp x).le) h₁ (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (mul_nonneg (hp x).le zero_le_one)
      _ = _ := by ring
  -- the variance
  have a₃ : |∫ x, l x*h x^2*atRisk d x ∂ν-∫ x, l₀ x*h x^2*atRisk d x ∂ν| ≤ B^2*∫ x, |l x-l₀ x| ∂ν := by
    rw [← integral_sub i₆ i₇,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => l x*h x^2*atRisk d x-l₀ x*h x^2*atRisk d x) (i₀.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have e : l x*h x^2*atRisk d x-l₀ x*h x^2*atRisk d x = h x^2*((l x-l₀ x)*atRisk d x) := by ring
    rw [e,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul (hh₂ x) (mul_le_of_le_one_right (abs_nonneg _) (hg x)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg B)
  have a₄ : |∫ x, l₀ x*h x^2*atRisk d x ∂ν-∫ x, l₀ x*h x^2*m x ∂ν| ≤ B^2*(δ/√(n : ℝ))*∫ x, l₀ x ∂ν := by
    rw [← integral_sub i₇ i₈,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => l₀ x*h x^2*atRisk d x-l₀ x*h x^2*m x) (hl₀.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have e : l₀ x*h x^2*atRisk d x-l₀ x*h x^2*m x = h x^2*(atRisk d x-m x)*l₀ x := by ring
    have h₁ : |atRisk d x-m x| ≤ δ/√(n : ℝ) := by
      rw [le_div_iff₀ hr,mul_comm]
      exact hd x
    rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hp₀ x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hh₂ x) h₁ (abs_nonneg _) (sq_nonneg B)) (hp₀ x)
  have h₄ := logLik_sub_logLik_eq_scoreAt (d := d) hn hl hp hl₀ hh hB t
  have e : t*√(n : ℝ)*∫ x, (l x-l₀ x)*h x*m x ∂ν+logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ)))-t*scoreAt ν l₀ d h-t^2/2*∫ x, l₀ x*h x^2*m x ∂ν =
      t*(√(n : ℝ)*(∫ x, (l x-l₀ x)*h x*m x ∂ν-∫ x, (l x-l₀ x)*h x*atRisk d x ∂ν))+(n*∫ x, l x*rest (t/√(n : ℝ)*h x)*atRisk d x ∂ν-t^2/2*∫ x, l x*h x^2*atRisk d x ∂ν)+
        t^2/2*((∫ x, l x*h x^2*atRisk d x ∂ν-∫ x, l₀ x*h x^2*atRisk d x ∂ν)+(∫ x, l₀ x*h x^2*atRisk d x ∂ν-∫ x, l₀ x*h x^2*m x ∂ν)) := by linarith
  rw [e]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ a₂) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left a₁ (abs_nonneg t)
  · rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg t) zero_le_two)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a₃ a₄)) (div_nonneg (sq_nonneg t) zero_le_two)

variable {Θ : Type*} [MeasurableSpace Θ]

/-- An upper bound for the Laplace transform under the unnormalized posterior on a set D of parameters. -/
theorem laplace_le {Pi : Measure Θ} {D : Set Θ} (hD : MeasurableSet D) {f g g' : Θ → ℝ} {c : ℝ} (h : ∀ θ ∈ D, f θ+g θ ≤ g' θ+c) :
    ∫⁻ θ in D, ENNReal.ofReal (Real.exp (f θ))*ENNReal.ofReal (Real.exp (g θ)) ∂Pi ≤ ENNReal.ofReal (Real.exp c)*∫⁻ θ in D, ENNReal.ofReal (Real.exp (g' θ)) ∂Pi := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' hD (Filter.Eventually.of_forall fun θ hθ => ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h θ hθ]))

/-- A lower bound for the Laplace transform under the unnormalized posterior on a set D of parameters. -/
theorem le_laplace {Pi : Measure Θ} {D : Set Θ} (hD : MeasurableSet D) {f g g' : Θ → ℝ} {c : ℝ} (h : ∀ θ ∈ D, g' θ+c ≤ f θ+g θ) :
    ENNReal.ofReal (Real.exp c)*∫⁻ θ in D, ENNReal.ofReal (Real.exp (g' θ)) ∂Pi ≤ ∫⁻ θ in D, ENNReal.ofReal (Real.exp (f θ))*ENNReal.ofReal (Real.exp (g θ)) ∂Pi := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' hD (Filter.Eventually.of_forall fun θ hθ => ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h θ hθ]))

end NonparametricBayes.HazardLaplace
end
