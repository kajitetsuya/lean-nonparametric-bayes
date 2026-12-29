/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HaarBias
public import NonparametricBayes.Survival.HazardFunctional
public import NonparametricBayes.Survival.PosteriorMass

/-! # Laplace transforms of the centered Haar coefficients
A bound for the Laplace transform of the centered coefficient of a Haar function of level k at the points √(k+1) and -√(k+1), under the posterior law on a set of hazard rates that are close to the true one. This is the case of Proposition 1 of Castillo and van der Pas, arXiv:2005.02889v3, p. 24 of the PDF, that Theorem 3 needs. The bound is not asymptotic.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardBounds
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardGaussian HazardPath

/-- The rate of the bias. -/
def biasRate (n K : ℕ) (c C ε : ℝ) : ℝ := √(n : ℝ)*ε*(C/c^2)/2^K

/-- The constant of the Laplace bound. -/
def boundConstant (c M ζ δ S R : ℝ) : ℝ := δ*(ζ/c)+Real.exp (S/c)*((M+ζ)*(c⁻¹)^2)+2*R

variable {Θ : Type*} [MeasurableSpace Θ] {n K : ℕ} {Pi : Measure Θ} {A : Set Θ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {l₀ m : ℝ → ℝ} {c C M ε ζ δ S R t : ℝ}

theorem integral_haar_abs_le (w : List Bool) : ∫ x, |haar w x| ∂unit ≤ 1 := by
  have e : ∀ x, |haar w x| = (√2)^w.length*(wordCell w).indicator 1 x := abs_haar_eq_sqrt w
  simp only [e]
  rw [unit,integral_const_mul,setIntegral_indicator (measurableSet_wordCell w),inter_eq_self_of_subset_right wordCell_subset]
  have h₁ : ∫ x in wordCell w, (1 : ℝ → ℝ) x = ((2 : ℝ)^w.length)⁻¹ := by
    rw [← volume_wordCell_eq w]
    simp
  have h₂ : (√2 : ℝ)^w.length ≤ 2^w.length := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩) _
  rw [h₁,← div_eq_mul_inv]
  exact div_le_one_of_le₀ h₂ (by positivity)

/-- A bound for the ratio gives a bound for the shifted integral. -/
theorem shift_le {ν : Measure ℝ} {h : ℝ → ℝ} {T : ℝ≥0∞} (hL : Measurable fun θ => logLik ν d (lam θ)) (hT₀ : T ≠ 0) (hT : shiftRatio Pi A ν d lam h t ≤ T) :
    ∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (tilt (lam θ) h (t/√(n : ℝ))))) ∂Pi ≤ T*∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi := by
  have hm : Measurable fun θ => ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) := (Real.measurable_exp.comp hL).ennreal_ofReal
  by_cases h₀ : ∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi = 0
  · have h₁ : Pi.restrict A = 0 := by
      have h₂ := (lintegral_eq_zero_iff hm).mp h₀
      rw [← ae_eq_bot,← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h₂] with θ hθ
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hθ
    simp [h₁]
  · by_cases h₁ : ∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi = ⊤
    · rw [h₁,ENNReal.mul_top hT₀]
      exact le_top
    · rw [shiftRatio] at hT
      have h₃ := mul_le_mul' hT (le_refl (∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (lam θ))) ∂Pi))
      rwa [mul_right_comm,ENNReal.inv_mul_cancel h₀ h₁,one_mul] at h₃

theorem lintegral_localLaw_le (hn : 0 < n) (hm : Regular m c C) (hl₀ : Integrable l₀ unit)
    (hM₀ : 0 ≤ M) (hM : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M) (hA : MeasurableSet A)
      (hl : ∀ θ ∈ A, Integrable (lam θ) unit) (hp : ∀ θ ∈ A, ∀ x, 0 < lam θ x)
    (h₁ : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂unit ≤ ε) (h₂ : ∀ θ ∈ A, ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ ζ) (hζ : 0 ≤ ζ) (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ) (hS₀ : 0 ≤ S) (hS : (K : ℝ)*2^K ≤ S^2*n)
    (hL : Measurable fun θ => logLik unit d (lam θ)) {w : List Bool} (hw : w.length < K) (hX : Measurable fun θ => coefficient unit d l₀ (haar w) (direction K m (haar w)) (lam θ)) (ht : |t| = √(w.length+1 : ℝ)) (hR : 0 ≤ R)
    (hT : shiftRatio Pi A unit d lam (direction K m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t*coefficient unit d l₀ (haar w) (direction K m (haar w)) (lam θ))) ∂localLaw Pi A unit d lam ≤ ENNReal.ofReal (Real.exp (boundConstant c M ζ δ S R*(w.length+1)+√(w.length+1 : ℝ)*(biasRate n K c C ε*(√2)^w.length))) := by
  have hs : IsStep K (haar w) := (haar_isStep w).mono hw
  have hc := hm.lower_pos
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hB (x : ℝ) : |direction K m (haar w) x| ≤ (√2)^w.length*c⁻¹ :=
      (hm.abs_direction_le hs x).trans (mul_le_mul_of_nonneg_right (abs_haar_le_sqrt w x) hci.le)
  have mh := measurable_direction K m (haar w)
  have hδ : 0 ≤ δ := (mul_nonneg hr.le (abs_nonneg _)).trans (hd 0)
  have b₂ : ∀ θ ∈ A, ∫ x, abs (lam θ x-l₀ x)*abs (direction K m (haar w) x) ∂unit ≤ ζ/c := fun θ hθ => by
    have i₁ : Integrable (fun x => abs (lam θ x-l₀ x)*abs (direction K m (haar w) x)) unit := integrable_mul (((hl θ hθ).sub hl₀).abs) (continuous_abs.measurable.comp mh) fun x => by
      rw [abs_abs]
      exact hB x
    have i₂ : Integrable (fun x => ζ*c⁻¹*|haar w x|) unit :=
        ((integrableOn_haar w _ measure_Ioc_lt_top.ne).abs).const_mul _
    have b : ∫ x, abs (lam θ x-l₀ x)*abs (direction K m (haar w) x) ∂unit ≤ ∫ x, ζ*c⁻¹*|haar w x| ∂unit := setIntegral_mono_on i₁ i₂ measurableSet_Ioc fun x hx =>
      (mul_le_mul (h₂ θ hθ x hx) (hm.abs_direction_le hs x) (abs_nonneg _) hζ).trans_eq (by ring)
    refine b.trans ?_
    rw [integral_const_mul,div_eq_mul_inv]
    exact mul_le_of_le_one_right (mul_nonneg hζ hci.le) (integral_haar_abs_le w)
  have b₃ : ∀ θ ∈ A, ∫ x, lam θ x*direction K m (haar w) x^2 ∂unit ≤ (M+ζ)*(c⁻¹)^2 :=
      fun θ hθ => hm.square_integral_le hw (hl θ hθ) (fun x => (hp θ hθ x).le) fun x hx => by
    linarith [(abs_le.mp (h₂ θ hθ x hx)).2,hM x hx]
  have hψ : ∀ x, |haar w x-direction K m (haar w) x*m x| ≤ (√2)^w.length*(C/c^2*((2 : ℝ)^K)⁻¹) :=
      hm.abs_sub_direction_le hs (fun x hx => haar_zero w hx) (abs_haar_le_sqrt w)
  have h :=
      HazardCoefficient.lintegral_localLaw_le (Pi := Pi) hn hA hl hp hl₀ (haar_isStep w).measurable
        mh hB hm.measurable hm.upper hd hψ h₁ b₂ b₃ hL hX t (T := R*(1+t^2))
          (shift_le hL (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hT)
  have t₁ : t^2 = w.length+1 := by rw [← sq_abs,ht,Real.sq_sqrt (by positivity)]
  have hu : (1 : ℝ) ≤ w.length+1 := by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
  have t₂ : |t| ≤ w.length+1 := by
    rw [ht]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  -- the exponent of the tilt is bounded
  have t₃ : abs t*((√2)^w.length*c⁻¹)/√(n : ℝ) ≤ S/c := by
    have a₁ : abs t*(√2)^w.length ≤ S*√(n : ℝ) := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hS₀ hr.le) |>.2
      rw [mul_pow,mul_pow,sq_abs,t₁,Real.sq_sqrt (Nat.cast_nonneg n),← pow_mul,mul_comm w.length 2,pow_mul,Real.sq_sqrt zero_le_two]
      refine le_trans (mul_le_mul ?_ (pow_le_pow_right₀ one_le_two hw.le) (by positivity) (Nat.cast_nonneg K)) hS
      exact_mod_cast hw
    rw [div_le_iff₀ hr]
    calc abs t*((√2)^w.length*c⁻¹) = abs t*(√2)^w.length*c⁻¹ := by ring
      _ ≤ S*√(n : ℝ)*c⁻¹ := mul_le_mul_of_nonneg_right a₁ hci.le
      _ = S/c*√(n : ℝ) := by ring
  refine h.trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hMζ' : 0 ≤ (M+ζ)*(c⁻¹)^2 := by positivity
  have s₁ : abs t*δ*(ζ/c) ≤ δ*(ζ/c)*(w.length+1) := by
    have := mul_le_mul_of_nonneg_left t₂ (mul_nonneg hδ (div_nonneg hζ hc.le))
    linarith
  have s₂ : t^2*Real.exp (abs t*((√2)^w.length*c⁻¹)/√(n : ℝ))*((M+ζ)*(c⁻¹)^2) ≤ Real.exp (S/c)*((M+ζ)*(c⁻¹)^2)*(w.length+1) := by
    rw [t₁]
    have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr t₃) hMζ'
    nlinarith
  have s₃ : R*(1+t^2) ≤ 2*R*(w.length+1) := by
    rw [t₁]
    nlinarith
  have s₄ : abs t*(√(n : ℝ)*((√2)^w.length*(C/c^2*((2 : ℝ)^K)⁻¹)*ε)) = √(w.length+1 : ℝ)*(biasRate n K c C ε*(√2)^w.length) := by
    rw [ht,biasRate]
    ring
  rw [boundConstant,s₄]
  linarith

end NonparametricBayes.HazardBounds
end
