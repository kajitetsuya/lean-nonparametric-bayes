/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardCoefficient

/-! # The Gaussian limit of the Laplace transform of a centered coefficient
Castillo and van der Pas, arXiv:2005.02889v3, Theorem 2, p. 8 of the PDF, for data sequences that satisfy the conclusions of the laws of large numbers. The Laplace transform under the posterior is bounded from both sides by a Gaussian one, times the ratio in the condition (Q) of the paper. Hence it converges to the Gaussian Laplace transform if the ratio converges to one, the distance to the true hazard rate converges to zero, and the bias is small.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.HazardGaussian
open HazardExpansion HazardLaplace HazardCoefficient

/-- The error of the Gaussian exponent. -/
def exponentError (n : ℕ) (t B δ η ε S S₀ : ℝ) : ℝ := abs t*(√(n : ℝ)*(η*ε))+abs t*(δ*(B*ε))+abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)*S+t^2/2*(B^2*ε+B^2*(δ/√(n : ℝ))*S₀)

/-- The ratio of the two integrals of the likelihood in the condition (Q). -/
def shiftRatio {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (Pi : Measure Θ) (A : Set Θ) (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi)⁻¹*∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (tilt (lam θ) h (t/√(n : ℝ))))) ∂Pi

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {Pi : Measure Θ} {A : Set Θ} {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {l₀ ψ h m : ℝ → ℝ} {B δ η ε S : ℝ}

theorem abs_coefficient_le_exponentError (hn : 0 < n) {l : ℝ → ℝ} (hl : Integrable l ν)
    (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hψ : Measurable ψ)
      (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1)
    (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (hη : ∀ x, |ψ x-h x*m x| ≤ η) (h₁ : ∫ x, |l x-l₀ x| ∂ν ≤ ε) (h₂ : ∫ x, l x ∂ν ≤ S) (t : ℝ) :
    |t*coefficient ν d l₀ ψ h l+logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ)))-t^2/2*∫ x, l₀ x*h x^2*m x ∂ν| ≤ exponentError n t B δ η ε S (∫ x, l₀ x ∂ν) := by
  have hr : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hη₀ : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hδ : 0 ≤ δ := (mul_nonneg hr (abs_nonneg _)).trans (hd 0)
  have hc : ∀ x, |h x*m x| ≤ B := fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm₁ x)).trans (hB x)
  have i₀ : Integrable (fun x => l x-l₀ x) ν := hl.sub hl₀
  have i₁ : Integrable (fun x => (l x-l₀ x)*(h x*m x)) ν := integrable_mul i₀ (hh.mul hm) hc
  have i₂ : Integrable (fun x => (l x-l₀ x)*(ψ x-h x*m x)) ν := integrable_mul i₀ (hψ.sub (hh.mul hm)) hη
  have i₃ : Integrable (fun x => (l x-l₀ x)*h x*m x) ν := i₁.congr (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
  have e : ∫ x, (l x-l₀ x)*ψ x ∂ν = ∫ x, (l x-l₀ x)*h x*m x ∂ν+∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν := by
    rw [← integral_add i₃ i₂]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (l x-l₀ x)*ψ x = (l x-l₀ x)*h x*m x+(l x-l₀ x)*(ψ x-h x*m x)
    ring
  have b : |∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν| ≤ η*ε := by
    refine (norm_integral_le_of_norm_le (f := fun x => (l x-l₀ x)*(ψ x-h x*m x)) (i₀.abs.const_mul η) (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hη x) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₁ hη₀
  have b₁ : |t*(√(n : ℝ)*∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν)| ≤ abs t*(√(n : ℝ)*(η*ε)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hr) (abs_nonneg t)
  have hS₀ : 0 ≤ ∫ x, l₀ x ∂ν := integral_nonneg hp₀
  have f := functional_error_le hn hl hp hl₀ hp₀ hh hB hm hm₁ hd t
  have g : abs t*(δ*(B*∫ x, |l x-l₀ x| ∂ν))+abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)*∫ x, l x ∂ν+t^2/2*(B^2*∫ x, |l x-l₀ x| ∂ν+B^2*(δ/√(n : ℝ))*∫ x, l₀ x ∂ν) ≤
      abs t*(δ*(B*ε))+abs t^3*B^3*Real.exp (abs t*B/√(n : ℝ))/√(n : ℝ)*S+t^2/2*(B^2*ε+B^2*(δ/√(n : ℝ))*∫ x, l₀ x ∂ν) := by
    gcongr
  have e₁ : t*coefficient ν d l₀ ψ h l+logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ)))-t^2/2*∫ x, l₀ x*h x^2*m x ∂ν =
      t*(√(n : ℝ)*∫ x, (l x-l₀ x)*(ψ x-h x*m x) ∂ν)+(t*√(n : ℝ)*∫ x, (l x-l₀ x)*h x*m x ∂ν+logLik ν d l-logLik ν d (tilt l h (t/√(n : ℝ)))-t*scoreAt ν l₀ d h-t^2/2*∫ x, l₀ x*h x^2*m x ∂ν) := by
    rw [coefficient,e]
    ring
  rw [e₁]
  refine (abs_add_le _ _).trans ((add_le_add b₁ (f.trans g)).trans_eq ?_)
  rw [exponentError]
  ring

/-- The two bounds for the Laplace transform. -/
theorem transform_bounds (hn : 0 < n) (hA : MeasurableSet A) (hl : ∀ θ ∈ A, Integrable (lam θ) ν) (hp : ∀ θ ∈ A, ∀ x, 0 < lam θ x) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hψ : Measurable ψ) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1)
    (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (hη : ∀ x, |ψ x-h x*m x| ≤ η) (h₁ : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂ν ≤ ε) (h₂ : ∀ θ ∈ A, ∫ x, lam θ x ∂ν ≤ S)
    (hL : Measurable fun θ => logLik ν d (lam θ)) (hX : Measurable fun θ => coefficient ν d l₀ ψ h (lam θ)) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t^2/2*∫ x, l₀ x*h x^2*m x ∂ν-exponentError n t B δ η ε S (∫ x, l₀ x ∂ν)))*shiftRatio Pi A ν d lam h t ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ))) ∂localLaw Pi A ν d lam ∧
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ))) ∂localLaw Pi A ν d lam ≤ ENNReal.ofReal (Real.exp (t^2/2*∫ x, l₀ x*h x^2*m x ∂ν+exponentError n t B δ η ε S (∫ x, l₀ x ∂ν)))*shiftRatio Pi A ν d lam h t := by
  have mg : Measurable fun θ => ENNReal.ofReal (Real.exp (t*coefficient ν d l₀ ψ h (lam θ))) := (Real.measurable_exp.comp (hX.const_mul t)).ennreal_ofReal
  have b (θ : Θ) (hθ : θ ∈ A) :=
      abs_le.mp
        (abs_coefficient_le_exponentError hn (hl θ hθ) (hp θ hθ) hl₀ hp₀ hψ hh hB hm hm₁ hd hη
          (h₁ θ hθ) (h₂ θ hθ) t)
  rw [lintegral_localLaw hL mg,shiftRatio]
  constructor
  · have k := le_laplace (Pi := Pi) hA (f := fun θ => t*coefficient ν d l₀ ψ h (lam θ)) (g := fun θ => logLik ν d (lam θ)) (g' := fun θ => logLik ν d (tilt (lam θ) h (t/√(n : ℝ)))) (c := t^2/2*∫ x, l₀ x*h x^2*m x ∂ν-exponentError n t B δ η ε S (∫ x, l₀ x ∂ν)) fun θ hθ => by linarith [(b θ hθ).1]
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl k
  · have k := laplace_le (Pi := Pi) hA (f := fun θ => t*coefficient ν d l₀ ψ h (lam θ)) (g := fun θ => logLik ν d (lam θ)) (g' := fun θ => logLik ν d (tilt (lam θ) h (t/√(n : ℝ)))) (c := t^2/2*∫ x, l₀ x*h x^2*m x ∂ν+exponentError n t B δ η ε S (∫ x, l₀ x ∂ν)) fun θ hθ => by linarith [(b θ hθ).2]
    rw [mul_left_comm (ENNReal.ofReal _)]
    exact mul_le_mul' le_rfl k

/-- The error tends to zero along a sequence. -/
theorem tendsto_exponentError {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {η ε : ℕ → ℝ}
    (t B δ S S₀ : ℝ) (hε : Tendsto ε atTop (𝓝 0))
      (hη : Tendsto (fun j => √(N j : ℝ)*(η j*ε j)) atTop (𝓝 0)) :
    Tendsto (fun j => exponentError (N j) t B δ (η j) (ε j) S S₀) atTop (𝓝 0) := by
  have hr : Tendsto (fun j => √(N j : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h₀ (c : ℝ) : Tendsto (fun j => c/√(N j : ℝ)) atTop (𝓝 0) := hr.const_div_atTop c
  have h₁ : Tendsto (fun j => Real.exp (abs t*B/√(N j : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (h₀ (abs t*B))
    rwa [Real.exp_zero] at h
  have a₁ := hη.const_mul (abs t)
  have a₂ := ((hε.const_mul B).const_mul δ).const_mul (abs t)
  have a₃ := ((h₁.mul (h₀ 1)).const_mul (abs t^3*B^3)).mul_const S
  have a₄ := ((hε.const_mul (B^2)).add (((h₀ δ).const_mul (B^2)).mul_const S₀)).const_mul (t^2/2)
  have a := ((a₁.add a₂).add a₃).add a₄
  simp only [mul_zero,zero_mul,add_zero] at a
  refine a.congr fun j => ?_
  rw [exponentError]
  ring

/-- The limit of the Laplace transform of a centered coefficient. -/
theorem tendsto_lintegral_localLaw {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {Θ : ℕ → Type*}
    [∀ j, MeasurableSpace (Θ j)] {Pi : ∀ j, Measure (Θ j)} {A : ∀ j, Set (Θ j)}
      {d : ∀ j, Fin (N j) → ℝ × Bool} {lam : ∀ j, Θ j → ℝ → ℝ} {ψ : ℝ → ℝ} {h : ℕ → ℝ → ℝ}
        {η ε : ℕ → ℝ} {V : ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hl : ∀ j, ∀ θ ∈ A j, Integrable (lam j θ) ν) (hp : ∀ j, ∀ θ ∈ A j, ∀ x, 0 < lam j θ x) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hψ : Measurable ψ) (hh : ∀ j, Measurable (h j)) (hB : ∀ j x, |h j x| ≤ B) (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1)
    (hd : ∀ j x, √(N j : ℝ)*|atRisk (d j) x-m x| ≤ δ) (hη : ∀ j x, |ψ x-h j x*m x| ≤ η j) (h₁ : ∀ j, ∀ θ ∈ A j, ∫ x, |lam j θ x-l₀ x| ∂ν ≤ ε j) (h₂ : ∀ j, ∀ θ ∈ A j, ∫ x, lam j θ x ∂ν ≤ S)
    (hL : ∀ j, Measurable fun θ => logLik ν (d j) (lam j θ)) (hX : ∀ j, Measurable fun θ => coefficient ν (d j) l₀ ψ (h j) (lam j θ))
    (hε : Tendsto ε atTop (𝓝 0)) (hb : Tendsto (fun j => √(N j : ℝ)*(η j*ε j)) atTop (𝓝 0)) (hV : Tendsto (fun j => ∫ x, l₀ x*h j x^2*m x ∂ν) atTop (𝓝 V)) (t : ℝ) (hQ : Tendsto (fun j => shiftRatio (Pi j) (A j) ν (d j) (lam j) (h j) t) atTop (𝓝 1)) :
    Tendsto (fun j => ∫⁻ θ, ENNReal.ofReal (Real.exp (t*coefficient ν (d j) l₀ ψ (h j) (lam j θ))) ∂localLaw (Pi j) (A j) ν (d j) (lam j)) atTop (𝓝 (ENNReal.ofReal (Real.exp (t^2/2*V)))) := by
  have a := tendsto_exponentError hN t B δ S (∫ x, l₀ x ∂ν) hε hb
  have lim {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 (t^2/2*V))) : Tendsto (fun j => ENNReal.ofReal (Real.exp (s j))*shiftRatio (Pi j) (A j) ν (d j) (lam j) (h j) t) atTop (𝓝 (ENNReal.ofReal (Real.exp (t^2/2*V)))) := by
    have h₃ : Tendsto (fun j => ENNReal.ofReal (Real.exp (s j))) atTop (𝓝 (ENNReal.ofReal (Real.exp (t^2/2*V)))) := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hs)
    have h₄ := ENNReal.Tendsto.mul h₃ (Or.inr ENNReal.one_ne_top) hQ (Or.inl one_ne_zero)
    rwa [mul_one] at h₄
  have l₁ := lim (s := fun j => t^2/2*∫ x, l₀ x*h j x^2*m x ∂ν-exponentError (N j) t B δ (η j) (ε j) S (∫ x, l₀ x ∂ν)) (by simpa using (hV.const_mul (t^2/2)).sub a)
  have l₂ := lim (s := fun j => t^2/2*∫ x, l₀ x*h j x^2*m x ∂ν+exponentError (N j) t B δ (η j) (ε j) S (∫ x, l₀ x ∂ν)) (by simpa using (hV.const_mul (t^2/2)).add a)
  have b : ∀ᶠ j in atTop, 0 < N j := hN.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l₁ l₂ (b.mono fun j hj => ?_) (b.mono fun j hj => ?_)
  · exact (transform_bounds hj (hA j) (hl j) (hp j) hl₀ hp₀ hψ (hh j) (hB j) hm hm₁ (hd j) (hη j) (h₁ j) (h₂ j) (hL j) (hX j) t).1
  · exact (transform_bounds hj (hA j) (hl j) (hp j) hl₀ hp₀ hψ (hh j) (hB j) hm hm₁ (hd j) (hη j) (h₁ j) (h₂ j) (hL j) (hX j) t).2

end NonparametricBayes.HazardGaussian
end
