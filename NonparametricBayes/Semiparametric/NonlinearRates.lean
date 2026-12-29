/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NonlinearTheorem

/-! # Gaussian priors for nonlinear regression
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Conditions 3.1–3.6 and Theorems 3.7 and 3.8, journal pp. 3265–3268 (PDF pp. 11–14). Here the parameter space is a separable Banach space. The source allows any measurable linear subspace of the bounded functions. A continuous linear map into a Hilbert space gives the functional and the posterior mean. The noise level is arbitrary. The limiting variance is the square of the noise level times the printed one, and the two agree at noise level one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

section Entropy
variable {D : Type*} [PseudoMetricSpace D]

theorem entropy_antitone (S : Set D) : Antitone (entropyRoot S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · intro a b _
    simp [entropyRoot]
  · exact entropyRoot_anti hS

theorem entropyIntegral_eq (S : Set D) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    entropyIntegral S (c*r) = ENNReal.ofReal c*∫⁻ e in Ioc 0 r, entropyRoot S (c*e) := by
  have h₁ := lintegral_map_equiv (μ := volume) ((Ioc 0 (c*r)).indicator (entropyRoot S))
    (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have h₂ : volume.map (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc.ne'
  rw [h₂,lintegral_smul_measure,lintegral_indicator measurableSet_Ioc] at h₁
  have h₃ : (fun e => (Ioc 0 (c*r)).indicator (entropyRoot S) ((Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv e)) =
      (Ioc 0 r).indicator fun e => entropyRoot S (c*e) := by
    funext e
    change (Ioc 0 (c*r)).indicator (entropyRoot S) (c*e) = _
    have h₄ : c*e ∈ Ioc 0 (c*r) ↔ e ∈ Ioc 0 r := by
      simp only [mem_Ioc,mul_pos_iff_of_pos_left hc,mul_le_mul_iff_right₀ hc]
    by_cases he : e ∈ Ioc 0 r
    · rw [indicator_of_mem he,indicator_of_mem (h₄.mpr he)]
    · rw [indicator_of_notMem he,indicator_of_notMem fun h => he (h₄.mp h)]
  rw [h₃,lintegral_indicator measurableSet_Ioc,abs_of_pos (inv_pos.mpr hc)] at h₁
  rw [← h₁,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul]
  rfl

/-- The entropy integral grows at most linearly. -/
theorem entropyIntegral_le (S : Set D) {c : ℝ} (hc : 1 ≤ c) (r : ℝ) :
    entropyIntegral S (c*r) ≤ ENNReal.ofReal c*entropyIntegral S r := by
  rw [entropyIntegral_eq S (one_pos.trans_le hc)]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun e he => entropy_antitone S ?_) _
  exact le_mul_of_one_le_left he.1.le hc

/-- The entropy integral at a radius is controlled at its square. -/
theorem ofReal_mul_entropyIntegral_le (S : Set D) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ENNReal.ofReal b*entropyIntegral S b ≤ ENNReal.ofReal (b^2)*∫⁻ e in Ioc 0 1, entropyRoot S (b^2*e) := by
  have h₁ := entropyIntegral_le S (c := b⁻¹) ((one_le_inv₀ hb).mpr hb₁) (b^2)
  have h₂ : b⁻¹*b^2 = b := by field_simp
  have h₃ := entropyIntegral_eq S (pow_pos hb 2) 1
  rw [mul_one] at h₃
  rw [h₂] at h₁
  rw [← h₃]
  refine (mul_le_mul_right h₁ _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hb.le,mul_inv_cancel₀ hb.ne',ENNReal.ofReal_one,one_mul]

end Entropy

section External
variable {D : Type*} [PseudoMetricSpace D]

/-- The root of the metric entropy with centers anywhere, as in (18). -/
def externalRoot (S : Set D) (e : ℝ) : ℝ≥0∞ :=
  if externalCoveringNumber e.toNNReal S = ⊤ then ∞ else
    ENNReal.ofReal √(log (2*(externalCoveringNumber e.toNNReal S).toNat))

theorem entropyRoot_le_externalRoot (S : Set D) {e : ℝ} : entropyRoot S (2*e) ≤
    externalRoot S e := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [entropyRoot]
  unfold entropyRoot externalRoot
  by_cases h : externalCoveringNumber e.toNNReal S = ⊤
  · simp [h]
  have h₁ : (2*e).toNNReal = 2*e.toNNReal := by
    rw [Real.toNNReal_mul two_pos.le]
    simp
  have h₂ : coveringNumber (2*e).toNNReal S ≤ externalCoveringNumber e.toNNReal S := by
    rw [h₁]
    exact coveringNumber_two_mul_le_externalCoveringNumber _ _
  have h₃ : coveringNumber (2*e).toNNReal S ≠ ⊤ := ne_top_of_le_ne_top h h₂
  rw [ite_eq_right h,ite_eq_right h₃]
  have h₄ : 0 < (coveringNumber (2*e).toNNReal S).toNat := by
    refine Nat.pos_of_ne_zero fun h₀ => ?_
    rcases (ENat.toNat_eq_zero).mp h₀ with h₅|h₅
    · exact hS.ne_empty (coveringNumber_eq_zero.mp h₅)
    · exact h₃ h₅
  have h₅ : ((coveringNumber (2*e).toNNReal S).toNat:ℝ) ≤ (externalCoveringNumber e.toNNReal S).toNat := by
    exact_mod_cast ENat.toNat_le_toNat h₂ h
  have h₆ : (0:ℝ) < (coveringNumber (2*e).toNNReal S).toNat := by exact_mod_cast h₄
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (log_le_log (by positivity) (by linarith)))

/-- Centers in the set cost a factor of two in the integral (18). -/
theorem entropy_external_le (S : Set D) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∫⁻ e in Ioc 0 r, entropyRoot S (c*e) ≤ 2*∫⁻ e in Ioc 0 r, externalRoot S (c*e) := by
  have h₁ := entropyIntegral_eq S hc r
  have h₂ := entropyIntegral_eq S (mul_pos two_pos hc) (r/2)
  have h₃ : 2*c*(r/2) = c*r := by ring
  rw [h₃,h₁,ENNReal.ofReal_mul two_pos.le,mul_comm (ENNReal.ofReal 2),mul_assoc] at h₂
  have h₄ := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h₂
  rw [h₄]
  simp only [ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (le_trans (lintegral_mono fun e => ?_)
    (lintegral_mono' (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (by linarith))) le_rfl)) _
  rw [mul_assoc]
  exact entropyRoot_le_externalRoot S
end External

/-- The printed rate in Condition 3.4 implies the one that is used. -/
theorem tendsto_rate_of_square {ι : Type*} {l : Filter ι} {n : ι → ℕ} {δ : ι → ℝ}
    (h : Tendsto (fun i => (n i:ℝ)^2*exp (-(n i*δ i^2))) l (𝓝 0)) :
    Tendsto (fun i => n i*exp (-(n i*δ i^2))) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => by positivity) fun i => ?_
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have h₁ : ((n i:ℕ):ℝ) ≤ ((n i^2:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_self_pow two_ne_zero (n i))
  rwa [Nat.cast_pow] at h₁

/-- The printed exponent is large enough when the noise level is at least one. -/
theorem add_inv_sq_lt_exponent {C d s : ℝ} (hs : 1 ≤ s) : d+(s^2)⁻¹ < 2*(2*C^2+1)+d := by
  have h₁ : (s^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  nlinarith [sq_nonneg C]

variable {X V E H : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} {l : Filter ι}

/-- The conditions of the source on the model, the prior, and the rates, with the noise level explicit. The
numbers `A` and `B` bound the entropy integrals in (20) and (21). The assumption on the exponent holds for the
printed exponent when `(s^2)⁻¹ < 4*C^2+2`, and in particular for every noise level of at least one. The notation of
the source is `T = I_θ₀`, `h = ψ̃`, `μ = Π_N`, `S = Θ_N`, `δ = δ_N`, `b = δ̄_N`, `σ = σ_N` (the approximation error,
not the noise), `A = J_N(1, δ̄_N²)`, `B = J_N(σ_N, 1)`, `c = ‖ψ̃‖` in the space of the prior, and `d = d̄`. -/
structure GaussianRates (l : Filter ι) (G : E → X → V) (T : E →ₗ[ℝ] X → V) (U : E →L[ℝ] H) (ψ : H)
    (Λ : Measure X) (s : ℝ) (θ₀ h : E) (n : ι → ℕ) (μ : ι → Measure E) (S : ι → Set E)
    (δ b σ A B c : ι → ℝ) (C d L : ℝ) : Prop where
  noise : 0 < s
  map_measurable : Measurable (Function.uncurry G)
  linear_measurable : ∀ u, Measurable (T u)
  nonneg : 0 ≤ C
  bounded : ∀ θ x, ‖G θ x‖ ≤ C
  lipschitz : ∀ θ η x, ‖G θ x-G η x‖ ≤ C*‖θ-η‖
  linear_bound : ∀ u x, ‖T u x‖ ≤ C*‖u‖
  represented : ∀ u, inner ℝ ψ (U u) = pairing T Λ h u
  size : Tendsto (fun i => (n i:ℝ)) l atTop
  centered : ∀ i, (∫ θ, θ ∂μ i) = 0
  moment : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ᶠ i in l, ∫⁻ θ, ‖U θ‖ₑ^4 ∂μ i ≤ M
  rate : Tendsto (fun i => n i*exp (-(n i*δ i^2))) l (𝓝 0)
  mass_nonneg : 0 ≤ d
  mass : ∀ᶠ i in l, ENNReal.ofReal (exp (-(d*(n i*δ i^2)))) ≤ μ i {θ | ∫ x, ‖G θ x-G θ₀ x‖^2 ∂Λ ≤ δ i^2}
  direction_nonneg : ∀ i, 0 ≤ c i
  direction : ∀ i, ∀ M : StrongDual ℝ E, |M h| ≤ c i*√(∫ θ, M θ^2 ∂μ i)
  direction_small : Tendsto (fun i => δ i*c i) l (𝓝 0)
  exponent : d+(s^2)⁻¹ < L
  measurable : ∀ i, MeasurableSet (S i)
  radius : Tendsto b l (𝓝 0)
  wide : Tendsto (fun i => √(n i)*b i) l atTop
  near : ∀ᶠ i in l, ∀ θ ∈ S i, ‖θ-θ₀‖ ≤ b i
  error_pos : ∀ᶠ i in l, 0 < σ i
  error : ∀ t : ℝ, ∀ᶠ i in l, ∀ θ ∈ S i, ∫ x, ‖remainder G T θ₀ (θ-(t/√(n i)) • h) x‖^2 ∂Λ ≤ σ i^2
  square_bound : ∀ᶠ i in l, ∫⁻ e in Ioc 0 1, entropyRoot (S i) (b i^2*e) ≤ ENNReal.ofReal (A i)
  noise_bound : ∀ᶠ i in l, entropyIntegral (S i) (σ i) ≤ ENNReal.ofReal (B i)
  noise_nonneg : ∀ i, 0 ≤ B i
  square_entropy : Tendsto (fun i => √(n i)*b i^2*A i) l (𝓝 0)
  bias : Tendsto (fun i => n i*(σ i^2+σ i*b i)) l (𝓝 0)
  noise_entropy : Tendsto (fun i => √(n i)*B i) l (𝓝 0)
  noise_start : Tendsto (fun i => b i*√(log (n i))*B i^2/σ i^2) l (𝓝 0)

/-- The conditions of the source with a version of the posterior and Condition 3.5 on the excluded mass. -/
structure GaussianConditions (l : Filter ι) (G : E → X → V) (hG : Measurable (Function.uncurry G))
    (T : E →ₗ[ℝ] X → V) (U : E →L[ℝ] H) (ψ : H) (Λ : Measure X) [IsProbabilityMeasure Λ] (s : ℝ) (θ₀ h : E)
    (n : ι → ℕ) (μ : ι → Measure E) [∀ i, IsGaussian (μ i)] (R : ∀ i, Kernel (Fin (n i) → X × V) E)
    [∀ i, IsMarkovKernel (R i)] (S : ι → Set E) (δ b σ A B c : ι → ℝ) (C d L : ℝ) : Prop where
  rates : GaussianRates l G T U ψ Λ s θ₀ h n μ S δ b σ A B c C d L
  posterior : ∀ i, IsPosterior (μ i) (regressionModel hG Λ s (n i)) (R i)
  excluded : Tendsto (fun q : Σ i, Fin (n i) → X × V => R q.1 q.2 (S q.1)ᶜ/
    ENNReal.ofReal (exp (-((L+1)*(n q.1*δ q.1^2))))) (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 0)

/-- The factor that changes the approximation error to unit noise. -/
def noiseFactor (s : ℝ) : ℝ := max 1 s⁻¹

variable {G : E → X → V} {hG : Measurable (Function.uncurry G)} {T : E →ₗ[ℝ] X → V} {U : E →L[ℝ] H} {ψ : H}
    {Λ : Measure X} [IsProbabilityMeasure Λ] {s : ℝ} {θ₀ h : E} {n : ι → ℕ} {μ : ι → Measure E}
    [∀ i, IsGaussian (μ i)] {R : ∀ i, Kernel (Fin (n i) → X × V) E} [∀ i, IsMarkovKernel (R i)] {S : ι → Set E}
    {δ b σ A B c : ι → ℝ} {C d L : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace X] in
theorem remainder_eq (s : ℝ) (θ₀ θ : E) (x : X) :
    remainder (whiten s G) (s⁻¹ • T) θ₀ θ x = s⁻¹ • remainder G T θ₀ θ x := by
  simp only [remainder,whiten,LinearMap.smul_apply,Pi.smul_apply,smul_sub]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Λ] in
theorem whitened_pairing_eq (hs : s ≠ 0) (h u : E) : pairing (s⁻¹ • T) Λ (s^2 • h) u =
    pairing T Λ h u := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [LinearMap.smul_apply,Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Λ] in
/-- The variance after the change to unit noise. -/
theorem information_eq (hs : s ≠ 0) (h : E) :
    information (s⁻¹ • T) Λ (s^2 • h) = (s^2*∫ x, ‖T h x‖^2 ∂Λ).toNNReal := by
  rw [information,← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [LinearMap.smul_apply,Pi.smul_apply,map_smul]
  rw [smul_smul,norm_smul,mul_pow,norm_eq_abs,sq_abs]
  congr 1
  field_simp

section Conditions
variable (hc : GaussianRates l G T U ψ Λ s θ₀ h n μ S δ b σ A B c C d L)
include hc

omit [CompleteSpace E] [BorelSpace E] [CompleteSpace H] [SecondCountableTopology E] [IsProbabilityMeasure Λ] [∀ i, IsGaussian (μ i)]
  [FiniteDimensional ℝ V] in
theorem GaussianRates.forwardMap_whiten : ForwardMap (whiten s G) (s⁻¹ • T) (s⁻¹*C) where
  measurable := whiten_measurable hc.map_measurable s
  linear_measurable u := (hc.linear_measurable u).const_smul s⁻¹
  nonneg := mul_nonneg (inv_nonneg.mpr hc.noise.le) hc.nonneg
  lipschitz θ η x := by
    rw [whiten,whiten,← smul_sub,norm_smul,norm_of_nonneg (inv_nonneg.mpr hc.noise.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.lipschitz θ η x) (inv_nonneg.mpr hc.noise.le)
  linear_bound u x := by
    rw [LinearMap.smul_apply,Pi.smul_apply,norm_smul,norm_of_nonneg (inv_nonneg.mpr hc.noise.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.linear_bound u x) (inv_nonneg.mpr hc.noise.le)

omit [CompleteSpace E] [BorelSpace E] [CompleteSpace H] [IsProbabilityMeasure Λ] [∀ i, IsGaussian (μ i)]
  [FiniteDimensional ℝ V] [BorelSpace V] [SecondCountableTopology E] in
theorem GaussianRates.norm_whiten_le (θ : E) (x : X) : ‖whiten s G θ x-whiten s G θ₀ x‖ ≤
    2*(s⁻¹*C) := by
  have h₁ (η : E) : ‖whiten s G η x‖ ≤ s⁻¹*C := by
    rw [whiten,norm_smul,norm_of_nonneg (inv_nonneg.mpr hc.noise.le)]
    exact mul_le_mul_of_nonneg_left (hc.bounded η x) (inv_nonneg.mpr hc.noise.le)
  rw [two_mul]
  exact norm_sub_le_of_le (h₁ θ) (h₁ θ₀)

omit [CompleteSpace E] [BorelSpace E] [CompleteSpace H] [∀ i, IsGaussian (μ i)]
  [FiniteDimensional ℝ V] [BorelSpace V] [SecondCountableTopology E] [IsProbabilityMeasure Λ] in
theorem GaussianRates.local_rates :
    LocalRates l (whiten s G) (s⁻¹ • T) Λ θ₀ (s^2 • h) n S b fun i => noiseFactor s*σ i := by
  have hk : 1 ≤ noiseFactor s := le_max_left _ _
  have hk₀ : 0 < noiseFactor s := one_pos.trans_le hk
  have hb : ∀ᶠ i in l, 0 < b i := by
    filter_upwards [hc.wide.eventually_gt_atTop 0] with i hi using pos_of_mul_pos_right hi (sqrt_nonneg _)
  refine ⟨hc.size,hc.radius,hc.wide.eventually_ge_atTop 1,hc.error_pos.mono fun i hi => mul_pos hk₀ hi,hc.near,
    fun t => ?_,?_,?_,?_,?_⟩
  · filter_upwards [hc.error (t*s^2)] with i hi θ hθ
    have h₁ : (t/√(n i)) • s^2 • h = (t*s^2/√(n i)) • h := by
      rw [smul_smul]
      congr 1
      ring
    simp_rw [h₁,remainder_eq,norm_smul,mul_pow]
    rw [integral_const_mul]
    refine mul_le_mul ?_ (hi θ hθ) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    rw [norm_of_nonneg (inv_nonneg.mpr hc.noise.le)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hc.noise.le) (le_max_right _ _) 2
  · have h₁ := hc.bias.const_mul (noiseFactor s^2)
    rw [mul_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · filter_upwards [hb,hc.error_pos] with i hi hσ
      positivity
    · filter_upwards [hb,hc.error_pos] with i hi hσ
      have h₂ : noiseFactor s*(σ i*b i) ≤ noiseFactor s^2*(σ i*b i) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc _ = n i*(noiseFactor s^2*σ i^2+noiseFactor s*(σ i*b i)) := by ring
        _ ≤ n i*(noiseFactor s^2*σ i^2+noiseFactor s^2*(σ i*b i)) := by gcongr
        _ = _ := by ring
  · have h₁ := ENNReal.tendsto_ofReal (hc.noise_entropy.const_mul (noiseFactor s))
    rw [mul_zero,ENNReal.ofReal_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => zero_le) ?_
    filter_upwards [hc.noise_bound] with i hi
    calc _ ≤ ENNReal.ofReal √(n i)*(ENNReal.ofReal (noiseFactor s)*ENNReal.ofReal (B i)) :=
          mul_le_mul_right ((entropyIntegral_le _ hk _).trans (mul_le_mul_right hi _)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hk₀.le,← ENNReal.ofReal_mul (sqrt_nonneg _)]
        congr 1
        ring
  · have h₁ := ENNReal.tendsto_ofReal hc.noise_start
    rw [ENNReal.ofReal_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => zero_le) ?_
    filter_upwards [hc.noise_bound,hc.error_pos,hc.wide.eventually_ge_atTop 1,hc.size.eventually_ge_atTop (exp 1),hb]
      with i hi hσ hw hn hbi
    have hn₀ : (0:ℝ) < n i := (exp_pos 1).trans_le hn
    have hr : 0 < √(n i:ℝ) := sqrt_pos.mpr hn₀
    have hlog : 1 ≤ √(log (n i)) := one_le_sqrt.mpr ((le_log_iff_exp_le hn₀).mpr hn)
    have h₂ : entropyIntegral (S i) (noiseFactor s*σ i) ≤ ENNReal.ofReal (noiseFactor s*B i) := by
      rw [ENNReal.ofReal_mul hk₀.le]
      exact (entropyIntegral_le _ hk _).trans (mul_le_mul_right hi _)
    have h₃ : 0 < √(n i)*(noiseFactor s*σ i)^2 := by positivity
    have hB := hc.noise_nonneg i
    calc _ ≤ ENNReal.ofReal (noiseFactor s*B i)^2/ENNReal.ofReal (√(n i)*(noiseFactor s*σ i)^2) :=
          ENNReal.div_le_div_right (pow_le_pow_left₀ zero_le h₂ 2) _
      _ = ENNReal.ofReal ((noiseFactor s*B i)^2/(√(n i)*(noiseFactor s*σ i)^2)) := by
          rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_div_of_pos h₃]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
    have h₄ : (noiseFactor s*B i)^2/(√(n i)*(noiseFactor s*σ i)^2) = (√(n i))⁻¹*(B i^2/σ i^2) := by field_simp
    have h₅ : (√(n i:ℝ))⁻¹ ≤ b i*√(log (n i)) := by
      refine (inv_le_iff_one_le_mul₀' hr).mpr ?_
      nlinarith [mul_le_mul hw hlog zero_le_one (zero_le_one.trans hw)]
    rw [h₄,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h₅ (by positivity)
  · have h₁ := ENNReal.tendsto_ofReal hc.square_entropy
    rw [ENNReal.ofReal_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => zero_le) ?_
    filter_upwards [hc.square_bound,hb,hc.radius.eventually (ge_mem_nhds one_pos)] with i hi hbi hb₁
    calc _ = ENNReal.ofReal √(n i)*(ENNReal.ofReal (b i)*entropyIntegral (S i) (b i)) := by
          rw [ENNReal.ofReal_mul (sqrt_nonneg _),mul_assoc]
      _ ≤ ENNReal.ofReal √(n i)*(ENNReal.ofReal (b i^2)*ENNReal.ofReal (A i)) :=
          mul_le_mul_right ((ofReal_mul_entropyIntegral_le _ hbi hb₁).trans (mul_le_mul_right hi _))
            _
      _ = _ := by rw [← mul_assoc,← ENNReal.ofReal_mul (sqrt_nonneg _),← ENNReal.ofReal_mul (by positivity)]

omit [FiniteDimensional ℝ V] [BorelSpace V] [CompleteSpace E] [SecondCountableTopology E] [CompleteSpace H]
  [IsProbabilityMeasure Λ] in
theorem GaussianRates.exists_eventually_lintegral_sq_eNorm_le : ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ᶠ i in l, ∫⁻ θ, ‖pairing (s⁻¹ • T) Λ (s^2 • h) (θ-θ₀)‖ₑ^2 ∂μ i ≤ M := by
  obtain ⟨M,hM,hm⟩ := hc.moment
  let a := ‖ψ‖ₑ
  let z := ‖U θ₀‖ₑ
  refine ⟨2*(a^2*(1+M)+a^2*z^2),by finiteness,?_⟩
  filter_upwards [hm] with i hi
  have h₁ (θ : E) : ‖pairing (s⁻¹ • T) Λ (s^2 • h) (θ-θ₀)‖ₑ^2 ≤ 2*(a^2*(1+‖U θ‖ₑ^4)+a^2*z^2) := by
    rw [whitened_pairing_eq hc.noise.ne',← hc.represented,map_sub]
    have h₂ : ‖inner ℝ ψ (U θ-U θ₀)‖ₑ ≤ a*(‖U θ‖ₑ+z) := (eNorm_inner_le_eNorm _ _).trans
      (mul_le_mul_right (eNorm_sub_le) _)
    have h₃ : ‖U θ‖ₑ^2 ≤ 1+‖U θ‖ₑ^4 := by
      rcases le_total ‖U θ‖ₑ 1 with h | h
      · exact (pow_le_one₀ zero_le h).trans le_self_add
      · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
    calc _ ≤ (a*(‖U θ‖ₑ+z))^2 := pow_le_pow_left₀ zero_le h₂ 2
      _ = a^2*(‖U θ‖ₑ+z)^2 := mul_pow _ _ _
      _ ≤ a^2*(2*(‖U θ‖ₑ^2+z^2)) := by
        refine mul_le_mul_right ?_ _
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖U θ‖ₑ z (p := 2) one_le_two
        norm_num at this
        exact this
      _ = 2*(a^2*‖U θ‖ₑ^2+a^2*z^2) := by ring
      _ ≤ _ := by gcongr
  have hu : Measurable fun θ => ‖U θ‖ₑ^4 := U.continuous.eNorm.measurable.pow_const 4
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_const_mul _ (((hu.const_add 1).const_mul _).add_const _),
    lintegral_add_right _ measurable_const,lintegral_const_mul _ (hu.const_add 1),
    lintegral_add_left measurable_const]
  simp only [lintegral_const,measure_univ,mul_one]
  gcongr

omit [FiniteDimensional ℝ V] [BorelSpace V] [CompleteSpace H] [IsProbabilityMeasure Λ] in
theorem GaussianRates.prior_rates :
    PriorRates l (whiten s G) (s⁻¹ • T) Λ θ₀ (s^2 • h) n μ δ d (s^2)⁻¹ L := by
  have hs := hc.noise
  have hL : 0 < L := (add_nonneg hc.mass_nonneg (inv_nonneg.mpr (sq_nonneg s))).trans_lt hc.exponent
  refine ⟨hc.size,hc.rate,hc.mass_nonneg,inv_nonneg.mpr (sq_nonneg _),hc.exponent,?_,
      hc.exists_eventually_lintegral_sq_eNorm_le,?_⟩
  · filter_upwards [hc.mass] with i hi
    refine hi.trans (measure_mono fun θ hθ => ?_)
    change ∫ x, ‖whiten s G θ x-whiten s G θ₀ x‖^2 ∂Λ ≤ _
    simp_rw [whiten,← smul_sub,norm_smul,mul_pow]
    rw [integral_const_mul,norm_eq_abs,sq_abs,inv_pow]
    exact mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr (sq_nonneg _))
  · have h₁ (i) : ∃ f, ShiftScore (μ i) (s^2 • h) f ∧ shiftEnergy (μ i) f ≤ (s^2*c i)^2 := by
      refine exists_score (mul_nonneg (sq_nonneg s) (hc.direction_nonneg i)) _ fun M => ?_
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg s),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.direction i M) (sq_nonneg s)
    choose f hf he using h₁
    refine exists_gaussian_shift hc.centered (.of_forall hf) hc.size
        (tendsto_scale_atTop hc.size hc.rate) ?_ hL
    have h₂ := (hc.direction_small.pow 2).const_mul (s^4)
    rw [zero_pow two_ne_zero,mul_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun i => mul_nonneg (sq_nonneg _) (shiftEnergy_nonneg _ _)) fun i => ?_
    calc _ ≤ δ i^2*(s^2*c i)^2 := mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)
      _ = _ := by ring

end Conditions

omit [CompleteSpace H] in
/-- The printed conditions imply the general ones after the change to unit noise. -/
theorem GaussianConditions.regressionRates_inv_smul
    (hc : GaussianConditions l G hG T U ψ Λ s θ₀ h n μ R S δ b σ A B c C d L) :
    RegressionRates l G hG (s⁻¹ • T) ((innerSL ℝ ψ ∘L U : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) Λ s θ₀
    (s^2 • h) n μ R S δ b (fun i => noiseFactor s*σ i) (s⁻¹*C) (2*(s⁻¹*C)) d (s^2)⁻¹ L where
  noise := hc.rates.noise
  forward := hc.rates.forwardMap_whiten
  bounded := hc.rates.norm_whiten_le
  represented u := (hc.rates.represented u).trans (whitened_pairing_eq hc.rates.noise.ne' h u).symm
  measurable := hc.rates.measurable
  local_rates := hc.rates.local_rates
  prior_rates := hc.rates.prior_rates
  posterior := hc.posterior
  excluded := hc.excluded

/-- The printed efficient statistic: the functional at the truth plus an average of the noise against the
image of the representer. -/
def noiseStatistic (G : E → X → V) (T : E →ₗ[ℝ] X → V) (U : E →L[ℝ] H) (ψ : H) (θ₀ h : E) {k : ℕ}
    (y : Fin k → X × V) : ℝ := inner ℝ ψ (U θ₀)+(∑ i, inner ℝ ((y i).2-G θ₀ (y i).1) (T h (y i).1))/k

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace H] [MeasurableSpace X] in
theorem statistic_eq (hs : s ≠ 0) {k : ℕ} (y : Fin k → X × V) :
    efficientStatistic G (s⁻¹ • T) ((innerSL ℝ ψ ∘L U : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) s θ₀ (s^2 • h) y =
      noiseStatistic G T U ψ θ₀ h y := by
  unfold efficientStatistic noiseStatistic noiseSum
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply,Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp

omit [CompleteSpace E] [CompleteSpace H] [BorelSpace E] [SecondCountableTopology E] in
theorem posterior_integrable (hG : Measurable (Function.uncurry G)) (θ₀ : E) {ρ : Measure E} (hU : Integrable U ρ)
    {k : ℕ} (ω : Fin k → X × V) {F : Measure E} (hz : ∫⁻ θ, regressionWeight G θ₀ ω θ ∂ρ ∈ Ioo 0 ∞) :
    Integrable U (weightedUpdate ρ (regressionWeight G θ₀ ω) F) := by
  rw [weightedUpdate,ite_eq_left hz]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hz.1.ne')
  have hw : Measurable (regressionWeight G θ₀ ω) := (weight_measurable hG θ₀).comp measurable_prodMk_left
  have hb (θ : E) : regressionWeight G θ₀ ω θ ≤ ENNReal.ofReal (exp (∑ i, ‖(ω i).2‖^2/2)) := by
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (Finset.sum_le_sum fun i _ => ?_))
    have h₁ := norm_sub_sq_real (ω i).2 (G θ (ω i).1-G θ₀ (ω i).1)
    nlinarith [sq_nonneg ‖(ω i).2-(G θ (ω i).1-G θ₀ (ω i).1)‖]
  refine Integrable.mono_measure (hU.smul_measure (c := ENNReal.ofReal (exp (∑ i, ‖(ω i).2‖^2/2)))
    ENNReal.ofReal_ne_top) (Measure.le_iff.mpr fun W hW => ?_)
  rw [withDensity_apply _ hW,smul_apply,smul_eq_mul,← setLIntegral_const]
  exact lintegral_mono hb

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [CompleteSpace E]
  [CompleteSpace H] in
theorem mean_measurable (U : E →L[ℝ] H) (ψ : H) (θ₀ : E) (R : ∀ i, Kernel (Fin (n i) → X × V) E) (i : ι) :
    Measurable fun y : Fin (n i) → X × V => √(n i)*(inner ℝ ψ (∫ η, U η ∂R i y)-inner ℝ ψ (U θ₀)) := by
  have h₁ : StronglyMeasurable fun y => ∫ η, U η ∂R i y :=
    StronglyMeasurable.integral_kernel U.continuous.stronglyMeasurable
  exact (((innerSL ℝ ψ).continuous.comp_stronglyMeasurable h₁).measurable.sub_const _).const_mul _

variable (hc : GaussianConditions l G hG T U ψ Λ s θ₀ h n μ R S δ b σ A B c C d L)
include hc

omit [CompleteSpace H] in
/-- The posterior has a mean in the Hilbert space with probability tending to one. -/
theorem eventually_integrable_snd : ∀ᶠ q : Σ i, Fin (n i) → X × V in
    outerLimit l fun i => regressionModel hG Λ s (n i) θ₀, Integrable U (R q.1 q.2) := by
  refine hc.regressionRates_inv_smul.tendsto_to_data (M := 𝓟 {q | Integrable U (R q.1 q.2)})
      (g := id)
    (tendsto_principal.mpr ?_) (mem_principal_self _)
  have h₁ : ∀ᶠ q : Σ i, Fin (n i) → X × V in outerLimit l fun i => noiseLaw V Λ (n i),
      ∫⁻ θ, regressionWeight (whiten s G) θ₀ q.2 θ ∂μ q.1 ∈ Ioo 0 ∞ :=
    eventually_outerLimit (p := fun q : Σ i, Fin (n i) → X × V =>
      ∫⁻ θ, regressionWeight (whiten s G) θ₀ q.2 θ ∂μ q.1 ∈ Ioo 0 ∞)
      (.of_forall fun i => ae_lintegral_regressionWeight_mem_Ioo_zero (whiten_measurable hG s) θ₀
        (μ i))
  filter_upwards [hc.regressionRates_inv_smul.eventually_regressionData_eq_noisePosterior,h₁] with q
      hq hz
  change Integrable U (R q.1 (regressionData G s θ₀ q.2))
  rw [hq]
  exact posterior_integrable (whiten_measurable hG s) θ₀
    (U.integrable_comp (IsGaussian.integrable_id (μ := μ q.1))) q.2 hz

omit [CompleteSpace H] in
/-- Theorem 3.7 for Gaussian priors at any noise level. -/
theorem tendsto_gaussian_normal : Tendsto (fun q : Σ i, Fin (n i) → X × V => law (R q.1 q.2)
    (f := fun θ => √(n q.1)*(inner ℝ ψ (U θ)-noiseStatistic G T U ψ θ₀ h q.2))
    ((((innerSL ℝ ψ ∘L U).continuous.measurable).sub_const _).const_mul _))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀)
      (𝓝 (centered (s^2*∫ x, ‖T h x‖^2 ∂Λ).toNNReal)) := by
  have h₁ := tendsto_regression_normal hc.regressionRates_inv_smul
  rw [information_eq hc.rates.noise.ne'] at h₁
  refine h₁.congr fun q => law_congr _ _ rfl (funext fun θ => ?_)
  rw [statistic_eq hc.rates.noise.ne']
  rfl

/-- Theorem 3.8 for Gaussian priors at any noise level: the posterior law around the posterior mean. -/
theorem gaussian_bernstein_von_mises : Tendsto (fun q : Σ i, Fin (n i) → X × V => law (R q.1 q.2)
    (f := fun θ => √(n q.1)*(inner ℝ ψ (U θ)-inner ℝ ψ (∫ η, U η ∂R q.1 q.2)))
    ((((innerSL ℝ ψ ∘L U).continuous.measurable).sub_const _).const_mul _))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀)
      (𝓝 (centered (s^2*∫ x, ‖T h x‖^2 ∂Λ).toNNReal)) := by
  have h₁ := tendsto_regression_centered hc.regressionRates_inv_smul
  rw [information_eq hc.rates.noise.ne'] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_integrable_snd hc] with q hq
  refine law_congr _ _ rfl (funext fun θ => ?_)
  rw [← integral_inner hq]
  rfl

/-- Bound (35) for Gaussian priors: the posterior mean is asymptotically equivalent to the efficient statistic. -/
theorem tendsto_gaussian_gap : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
    √(n q.1)*(inner ℝ ψ (∫ η, U η ∂R q.1 q.2)-noiseStatistic G T U ψ θ₀ h q.2))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 0) := by
  refine (tendsto_regression_gap hc.regressionRates_inv_smul).congr' ?_
  filter_upwards [eventually_integrable_snd hc] with q hq
  rw [← integral_inner hq,statistic_eq hc.rates.noise.ne']
  rfl

/-- Theorem 3.8 for Gaussian priors at any noise level: the sampling law of the posterior mean. -/
theorem tendsto_gaussian_posteriorMean_normality [l.IsCountablyGenerated] :
    Tendsto (fun i => law (regressionModel hG Λ s (n i) θ₀) (mean_measurable U ψ θ₀ R i)) l
      (𝓝 (centered (s^2*∫ x, ‖T h x‖^2 ∂Λ).toNNReal)) := by
  have h₁ := tendsto_regression_sampling hc.regressionRates_inv_smul
  rw [information_eq hc.rates.noise.ne'] at h₁
  refine tendsto_weak_stable (mean_measurable U ψ θ₀ R) _ ?_ h₁
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_integrable_snd hc] with q hq
  rw [← integral_inner hq]
  exact (sub_self _).symm

end NonparametricBayes.NonlinearInverseProblem
