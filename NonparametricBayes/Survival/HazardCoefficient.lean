/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardLaplace

/-! # Laplace transforms of the centered coefficients under the posterior
Castillo and van der Pas, arXiv:2005.02889v3, the proof of Proposition 1, p. 24 of the PDF. The coefficient of the hazard rate against ψ is centered at the true coefficient plus the score of h, where h approximates ψ/M₀ and is a direction in which the prior can be shifted. The Laplace transform under the posterior on a set A is bounded by that of a Gaussian variable, times the factor from the shift of the prior. The bias comes from the difference ψ-hM₀, and the other error terms come from the random proportion at risk and from the size of the hazard rate on A.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardCoefficient
open HazardExpansion HazardLaplace

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}

/-- The posterior law on a set A of parameters, normalized on this set. -/
def localLaw (Pi : Measure Θ) (A : Set Θ) (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) : Measure Θ :=
  (∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi)⁻¹ • (Pi.restrict A).withDensity fun θ => ENNReal.ofReal (Real.exp (logLik ν d (lam θ)))

/-- The centered and scaled coefficient. -/
def coefficient (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (l₀ ψ h l : ℝ → ℝ) : ℝ := √(n : ℝ)*∫ x, (l x-l₀ x)*ψ x ∂ν-scoreAt ν l₀ d h

variable {Pi : Measure Θ} {A : Set Θ} {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {l₀ ψ h m : ℝ → ℝ} {B δ η ε D V T : ℝ}

theorem localLaw_le : localLaw Pi A ν d lam univ ≤ 1 := by
  rw [localLaw,smul_apply,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- The integral of a function under the posterior on A. -/
theorem lintegral_localLaw (hm : Measurable fun θ => logLik ν d (lam θ)) {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂localLaw Pi A ν d lam = (∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi)⁻¹*∫⁻ θ in A, g θ*ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi := by
  have h₁ : Measurable fun θ => ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) := (Real.measurable_exp.comp hm).ennreal_ofReal
  rw [localLaw,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ h₁ hg,smul_eq_mul]
  simp only [_root_.Pi.mul_apply,mul_comm]

/-- The bound for the exponent, for one hazard rate. -/
theorem coefficient_le (hn : 0 < n) {l : ℝ → ℝ} (hl : Integrable l ν) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ ν) (hψ : Measurable ψ) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1)
    (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (hη : ∀ x, |ψ x-h x*m x| ≤ η) (h₁ : ∫ x, |l x-l₀ x| ∂ν ≤ ε) (h₂ : ∫ x, abs (l x-l₀ x)*abs (h x) ∂ν ≤ D) (h₃ : ∫ x, l x*h x^2 ∂ν ≤ V) (t : ℝ) :
    t*coefficient ν d l₀ ψ h l+logLik ν d l ≤ logLik ν d (tilt l h (t/√(n : ℝ)))+(abs t*(√(n : ℝ)*(η*ε))+abs t*δ*D+t^2*Real.exp (abs t*B/√(n : ℝ))*V) := by
  have hr : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hη₀ : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hδ : 0 ≤ δ := (mul_nonneg hr (abs_nonneg _)).trans (hd 0)
  have hc : ∀ x, |h x*m x| ≤ B := fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm₁ x)).trans (hB x)
  have i₀ : Integrable (fun x => l x-l₀ x) ν := hl.sub hl₀
  have i₁ : Integrable (fun x => (l x-l₀ x)*(h x*m x)) ν := integrable_mul i₀ (hh.mul hm) hc
  have i₂ : Integrable (fun x => (l x-l₀ x)*(ψ x-h x*m x)) ν := integrable_mul i₀ (hψ.sub (hh.mul hm)) hη
  have e : ∫ x, (l x-l₀ x)*ψ x ∂ν = ∫ x, (l x-l₀ x)*h x*m x ∂ν+∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν := by
    have i₃ : Integrable (fun x => (l x-l₀ x)*h x*m x) ν := i₁.congr (Filter.Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
    rw [← integral_add i₃ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (l x-l₀ x)*ψ x = (l x-l₀ x)*h x*m x+(l x-l₀ x)*(ψ x-h x*m x)
    ring
  have b : |∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν| ≤ η*ε := by
    refine (norm_integral_le_of_norm_le (f := fun x => (l x-l₀ x)*(ψ x-h x*m x)) (i₀.abs.const_mul η) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hη x) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₁ hη₀
  have f := functional_le hn hl hp hl₀ hh hB hm hm₁ hd t
  have b₁ : t*(√(n : ℝ)*∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν) ≤ abs t*(√(n : ℝ)*(η*ε)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hr) (abs_nonneg t)
  have b₂ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (abs_nonneg t) hδ)
  have b₃ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sq_nonneg t) (Real.exp_nonneg (abs t*B/√(n : ℝ))))
  rw [coefficient,e]
  linarith

/-- The Laplace transform of a centered coefficient under the posterior on A. The last hypothesis is the condition on the shift of the prior. -/
theorem lintegral_localLaw_le (hn : 0 < n) (hA : MeasurableSet A)
    (hl : ∀ θ ∈ A, Integrable (lam θ) ν) (hp : ∀ θ ∈ A, ∀ x, 0 < lam θ x) (hl₀ : Integrable l₀ ν)
      (hψ : Measurable ψ) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hm : Measurable m)
        (hm₁ : ∀ x, |m x| ≤ 1)
    (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (hη : ∀ x, |ψ x-h x*m x| ≤ η) (h₁ : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂ν ≤ ε) (h₂ : ∀ θ ∈ A, ∫ x, abs (lam θ x-l₀ x)*abs (h x) ∂ν ≤ D) (h₃ : ∀ θ ∈ A, ∫ x, lam θ x*h x^2 ∂ν ≤ V)
    (hL : Measurable fun θ => logLik ν d (lam θ)) (hX : Measurable fun θ => coefficient ν d l₀ ψ h (lam θ)) (t : ℝ)
    (hT : ∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (tilt (lam θ) h (t/√(n : ℝ))))) ∂Pi ≤ ENNReal.ofReal (Real.exp T)*∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ))) ∂localLaw Pi A ν d lam ≤ ENNReal.ofReal (Real.exp (abs t*(√(n : ℝ)*(η*ε))+abs t*δ*D+t^2*Real.exp (abs t*B/√(n : ℝ))*V+T)) := by
  have mg : Measurable fun θ => ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ))) := (Real.measurable_exp.comp (hX.const_mul t)).ennreal_ofReal
  have k := laplace_le (Pi := Pi) hA fun θ hθ => coefficient_le hn (hl θ hθ) (hp θ hθ) hl₀ hψ hh hB hm hm₁ hd hη (h₁ θ hθ) (h₂ θ hθ) (h₃ θ hθ) t
  rw [lintegral_localLaw hL mg]
  set Z := ∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi
  set c := abs t*(√(n : ℝ)*(η*ε))+abs t*δ*D+t^2*Real.exp (abs t*B/√(n : ℝ))*V
  calc Z⁻¹*∫⁻ θ in A, ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ)))*ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi ≤ Z⁻¹*(ENNReal.ofReal (Real.exp c)*(ENNReal.ofReal (Real.exp T)*Z)) := mul_le_mul' le_rfl (k.trans (mul_le_mul' le_rfl hT))
    _ = ENNReal.ofReal (Real.exp (c+T))*(Z⁻¹*Z) := by
        rw [Real.exp_add c T,ENNReal.ofReal_mul (Real.exp_nonneg c)]
        ring
    _ ≤ ENNReal.ofReal (Real.exp (c+T))*1 := mul_le_mul' le_rfl (ENNReal.inv_mul_le_one _)
    _ = _ := mul_one _

end NonparametricBayes.HazardCoefficient
end
