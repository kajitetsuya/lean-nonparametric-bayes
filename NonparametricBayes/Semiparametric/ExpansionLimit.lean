/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RegressionEvidence

/-! # The local expansion along the rates
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Condition 3.6, Proposition 4.2, and Lemmas 4.3 and 4.4, journal pp. 3267 and 3271–3274 (PDF pp. 13 and 17–20). The error of the local expansion is uniform over the retained set. The entropy integrals here are the integrals of the actual covering numbers, so an upper bound for them is enough.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

/-- Uniform bounds with vanishing means give a vanishing supremum in outer probability. -/
theorem tendsto_iSup_eNorm {ι D : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {P : ∀ i, Measure (Y i)} {S : ι → Set D} {Z : ∀ i, D → Y i → ℝ} {c : ι → ℝ≥0∞} (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ i in l, (S i).Nonempty → ∃ F : Y i → ℝ≥0∞, Measurable F ∧
      (∀ᵐ y ∂P i, ∀ θ ∈ S i, ‖Z i θ y‖ₑ ≤ F y) ∧ ∫⁻ y, F y ∂P i ≤ c i) :
    Tendsto (fun q : Σ i, Y i => ⨆ θ ∈ S q.1, ‖Z q.1 θ q.2‖ₑ) (outerLimit l P) (𝓝 0) := by
  refine outerLimit_zero_iff.mpr fun ε hε => ?_
  let κ := min ε 1
  have hκ : κ ≠ 0 := (lt_min hε one_pos).ne'
  have hκ' : κ ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have h₁ : Tendsto (fun i => c i/κ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hc (Or.inr hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with i hi
  by_cases hS : (S i).Nonempty
  · obtain ⟨F,hF,h₂,h₃⟩ := hi hS
    refine (measure_mono_ae ?_).trans ((meas_ge_le_lintegral_div hF.aemeasurable hκ hκ').trans
      (ENNReal.div_le_div_right h₃ _))
    filter_upwards [h₂] with y hy hh
    exact (min_le_left ε 1).trans (le_trans hh (iSup₂_le hy))
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp [hε.ne']

theorem tendsto_real {ι : Type*} {l : Filter ι} {x : ι → ℝ} {y : ι → ℝ≥0∞} (hy : Tendsto y l (𝓝 0))
    (hx : ∀ᶠ i in l, 0 ≤ x i) (h : ∀ᶠ i in l, ENNReal.ofReal (x i) ≤ y i) : Tendsto x l (𝓝 0) := by
  have h₁ : Tendsto (fun i => ENNReal.ofReal (x i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy (.of_forall fun _ => bot_le) h
  have h₂ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
  exact h₂.congr' (hx.mono fun i hi => ENNReal.toReal_ofReal hi)

/-- The root of the entropy at one radius. -/
def rootEntropy {D : Type*} [PseudoMetricSpace D] (S : Set D) (r : ℝ) : ℝ :=
  √(log (2*(coveringNumber r.toNNReal S).toNat))

theorem ofReal_rootEntropy_le_entropyIntegral {D : Type*} [PseudoMetricSpace D] (S : Set D) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (r*rootEntropy S r) ≤ entropyIntegral S r := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp [rootEntropy]
  by_cases hN : coveringNumber r.toNNReal S = ⊤
  · simp [rootEntropy,hN]
  have h₁ : ENNReal.ofReal (rootEntropy S r) = entropyRoot S r := by rw [entropyRoot,ite_eq_right hN,rootEntropy]
  rw [ENNReal.ofReal_mul hr,h₁,mul_comm]
  have h₂ : ∫⁻ _ in Ioc 0 r, entropyRoot S r = entropyRoot S r*ENNReal.ofReal r := by
    rw [lintegral_const,Measure.restrict_apply_univ,volume_Ioc,sub_zero]
  rw [← h₂]
  exact setLIntegral_mono' measurableSet_Ioc fun e he => entropyRoot_anti hS he.2

theorem root_nonneg {D : Type*} [PseudoMetricSpace D] (S : Set D) (r : ℝ) : 0 ≤ rootEntropy S r := sqrt_nonneg _

theorem log_le_sq_rootEntropy {D : Type*} [PseudoMetricSpace D] (S : Set D) (r : ℝ) :
    log (2*(coveringNumber r.toNNReal S).toNat) ≤ rootEntropy S r^2 := by
  rw [rootEntropy,sq_sqrt']
  exact le_max_left _ _

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]

/-- The rates of a localized retained set. -/
structure LocalRates {ι : Type*} (l : Filter ι) (G : E → X → V) (T : E →ₗ[ℝ] X → V) (Λ : Measure X)
    (θ₀ h : E) (n : ι → ℕ) (S : ι → Set E) (b σ : ι → ℝ) : Prop where
  size : Tendsto (fun i => (n i:ℝ)) l atTop
  radius : Tendsto b l (𝓝 0)
  wide : ∀ᶠ i in l, 1 ≤ √(n i)*b i
  error_pos : ∀ᶠ i in l, 0 < σ i
  near : ∀ᶠ i in l, ∀ θ ∈ S i, ‖θ-θ₀‖ ≤ b i
  error : ∀ t : ℝ, ∀ᶠ i in l, ∀ θ ∈ S i, ∫ x, ‖remainder G T θ₀ (θ-(t/√(n i)) • h) x‖^2 ∂Λ ≤ σ i^2
  bias : Tendsto (fun i => n i*(σ i^2+σ i*b i)) l (𝓝 0)
  noise_entropy : Tendsto (fun i => ENNReal.ofReal √(n i)*entropyIntegral (S i) (σ i)) l (𝓝 0)
  noise_start : Tendsto (fun i => entropyIntegral (S i) (σ i)^2/ENNReal.ofReal (√(n i)*σ i^2)) l (𝓝 0)
  square_entropy : Tendsto (fun i => ENNReal.ofReal (√(n i)*b i)*entropyIntegral (S i) (b i)) l (𝓝 0)

variable {ι : Type*} {l : Filter ι} {G : E → X → V} {T : E →ₗ[ℝ] X → V} {C : ℝ} {Λ : Measure X}
    [IsProbabilityMeasure Λ] {θ₀ h : E} {n : ι → ℕ} {S : ι → Set E} {b σ : ι → ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [IsProbabilityMeasure Λ] in
theorem LocalRates.tendsto_root_size (hr : LocalRates l G T Λ θ₀ h n S b σ) :
    Tendsto (fun i => √(n i)) l atTop :=
  tendsto_sqrt_atTop.comp hr.size

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [IsProbabilityMeasure Λ] in
theorem LocalRates.radius_pos (hr : LocalRates l G T Λ θ₀ h n S b σ) : ∀ᶠ i in l, 0 < b i := by
  filter_upwards [hr.wide] with i hi
  by_contra hb
  have := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (n i:ℝ)) (not_lt.mp hb)
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [IsProbabilityMeasure Λ] in
theorem LocalRates.tendsto_error_size (hr : LocalRates l G T Λ θ₀ h n S b σ) :
    Tendsto (fun i => √(n i)*σ i) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => (√(n i)*σ i)^2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr.bias (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hr.error_pos,hr.radius_pos] with i hi hb
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos hi hb).le) (Nat.cast_nonneg _)
  have h₂ := h₁.sqrt
  rw [sqrt_zero] at h₂
  exact h₂.congr' (hr.error_pos.mono fun i hi => sqrt_sq (by positivity))

theorem start_le {L u a m p q : ℝ} (hL : L ≤ u^2) (hu : 0 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (hm : 0 ≤ m)
    (ha : a = min p q) : (L+m*a^2+1)/a ≤ (u+1)^2/p+(u+1)^2/q+m*q := by
  have h₀ : 0 < a := by rw [ha];exact lt_min hp hq
  have h₁ : (u+1)^2/a ≤ (u+1)^2/p+(u+1)^2/q := by
    rcases min_choice p q with h | h
    · rw [ha,h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ha,h]
      exact le_add_of_nonneg_left (by positivity)
  have h₂ : m*a ≤ m*q := mul_le_mul_of_nonneg_left (ha.trans_le (min_le_right _ _)) hm
  have h₃ : (L+m*a^2+1)/a ≤ (u+1)^2/a+m*a := by
    rw [div_add' _ _ _ h₀.ne',div_le_div_iff_of_pos_right h₀]
    nlinarith
  linarith

omit [MeasurableSpace E] in
theorem shift_norm (h : E) (t : ℝ) (k : ℕ) : ‖(t/√k) • h‖ = |t| * ‖h‖/√k := by
  rw [norm_smul,norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  ring

/-- The noise sums of the shift errors vanish uniformly. -/
theorem ForwardMap.tendsto_iSup_eNorm_noiseSum (hG : ForwardMap G T C)
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (t : ℝ) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V => ⨆ θ ∈ S q.1,
      ‖noiseSum (shiftError G T ((t/√(n q.1)) • h) θ) q.2‖ₑ) (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) := by
  have hC := hG.nonneg
  let K := 2*C*(|t| * ‖h‖)+1
  have hK : 0 < K := by positivity
  let u := fun i => rootEntropy (S i) (σ i)
  have hu (i) : 0 ≤ u i := root_nonneg _ _
  have e₁ : Tendsto (fun i => √(n i)*σ i*u i) l (𝓝 0) := by
    refine tendsto_real hr.noise_entropy ?_ ?_
    · filter_upwards [hr.error_pos] with i hi using mul_nonneg (by positivity) (hu i)
    · filter_upwards [hr.error_pos] with i hi
      rw [mul_assoc,ENNReal.ofReal_mul (sqrt_nonneg _)]
      exact mul_le_mul_right (ofReal_rootEntropy_le_entropyIntegral _ hi.le) _
  have e₂ : Tendsto (fun i => u i^2/√(n i)) l (𝓝 0) := by
    refine tendsto_real hr.noise_start (.of_forall fun i => by positivity) ?_
    filter_upwards [hr.error_pos,hr.size.eventually_gt_atTop 0] with i hi hn
    have h₁ : 0 < √(n i) := sqrt_pos.mpr hn
    have h₂ : u i^2/√(n i) = (σ i*u i)^2/(√(n i)*σ i^2) := by field_simp
    rw [h₂,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (mul_nonneg hi.le (hu i))]
    exact ENNReal.div_le_div_right
        (pow_le_pow_left₀ zero_le (ofReal_rootEntropy_le_entropyIntegral _ hi.le) 2) _
  have e₃ : Tendsto (fun i => 1/√(n i)) l (𝓝 0) := by
    simp_rw [one_div]
    exact hr.tendsto_root_size.inv_tendsto_atTop
  have e₄ := hr.tendsto_error_size
  let r := fun i => (u i+1)^2/(√(n i)/K)+(u i+1)^2/((u i+1)/(√(n i)*σ i))+4*(n i*σ i^2)*((u i+1)/(√(n i)*σ i))
  have e₅ : Tendsto r l (𝓝 0) := by
    have h₁ : Tendsto (fun i => K*(2*(u i^2/√(n i))+2*(1/√(n i)))+5*(√(n i)*σ i*u i+√(n i)*σ i)) l (𝓝 0) := by
      simpa using (((e₂.const_mul 2).add (e₃.const_mul 2)).const_mul K).add ((e₁.add e₄).const_mul 5)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · filter_upwards [hr.error_pos] with i hi
      have := hu i
      positivity
    · filter_upwards [hr.error_pos,hr.size.eventually_gt_atTop 0] with i hi hn
      have h₁ : 0 < √(n i) := sqrt_pos.mpr hn
      have h₂ : (n i:ℝ) = √(n i)^2 := (sq_sqrt hn.le).symm
      have h₃ : 0 < u i+1 := by linarith [hu i]
      have h₄ : (u i+1)^2/(√(n i)/K) = K*((u i+1)^2/√(n i)) := by field_simp
      have h₅ : (u i+1)^2/((u i+1)/(√(n i)*σ i)) = √(n i)*σ i*(u i+1) := by field_simp
      have h₆ : 4*(n i*σ i^2)*((u i+1)/(√(n i)*σ i)) = 4*(√(n i)*σ i*(u i+1)) := by
        rw [h₂,sqrt_sq h₁.le]
        field_simp
      have h₇ : (u i+1)^2/√(n i) ≤ 2*(u i^2/√(n i))+2*(1/√(n i)) := by
        rw [← mul_div_assoc,← mul_div_assoc,← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u i-1)]) h₁.le
      have h₈ := mul_le_mul_of_nonneg_left h₇ hK.le
      simp only [r]
      rw [h₄,h₅,h₆]
      linarith
  have e₆ : Tendsto (fun i => ENNReal.ofReal (r i)+12*ENNReal.ofReal (2*C)*
      (ENNReal.ofReal √(n i)*entropyIntegral (S i) (σ i))) l (𝓝 0) := by
    have h₁ := ENNReal.tendsto_ofReal e₅
    have h₂ := ENNReal.Tendsto.const_mul (a := 12*ENNReal.ofReal (2*C)) hr.noise_entropy
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    simpa using h₁.add h₂
  refine tendsto_iSup_eNorm (Z := fun i θ => noiseSum (shiftError G T ((t/√(n i)) • h) θ)) e₆ ?_
  filter_upwards [hr.error_pos,hr.size.eventually_gt_atTop 0,hr.error 0,hr.error t,
    hr.noise_entropy.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hn h₁ h₂ h₃ hS
  have hq : 0 < √(n i) := sqrt_pos.mpr hn
  have hJ : entropyIntegral (S i) (σ i) ≠ ∞ := fun hh => by
    rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne'] at h₃
    exact lt_irrefl _ h₃
  have hv : 0 < u i+1 := by linarith [hu i]
  let a := min (√(n i)/K) ((u i+1)/(√(n i)*σ i))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hB : a^2*(2*C*‖(t/√(n i)) • h‖)^2 ≤ 2 := by
    rw [shift_norm,← mul_pow]
    have h₄ : a*(2*C*(|t| * ‖h‖/√(n i))) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
      have h₅ : √(n i)/K*(2*C*(|t| * ‖h‖/√(n i))) = 2*C*(|t| * ‖h‖)/K := by field_simp
      rw [h₅,div_le_one hK]
      simp only [K]
      linarith
    have h₅ : 0 ≤ a*(2*C*(|t| * ‖h‖/√(n i))) := by positivity
    nlinarith
  have h₀ : ∀ θ ∈ S i, ∫ x, ‖remainder G T θ₀ θ x‖^2 ∂Λ ≤ σ i^2 := by simpa using h₁
  obtain ⟨F,hF,h₄,h₅⟩ := hG.exists_noise_row (n := n i) hS hi ha hB hJ h₀ h₂
  refine ⟨F,hF,h₄,h₅.trans (add_le_add ?_ (le_of_eq ?_))⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    have h₆ : (n i:ℝ)*(a^2*(4*σ i^2)) = 4*(n i*σ i^2)*a^2 := by ring
    rw [h₆]
    exact start_le (log_le_sq_rootEntropy _ _) (hu i) (by positivity) (by positivity)
        (by positivity) rfl
  · rw [ENNReal.ofReal_mul (sqrt_nonneg _)]
    ring

/-- The centered sums of the squares vanish uniformly. -/
theorem ForwardMap.tendsto_iSup_eNorm_centeredSum (hG : ForwardMap G T C)
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (t : ℝ) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V => ⨆ θ ∈ S q.1,
      ‖centeredSum Λ (squareGap G θ₀ ((t/√(n q.1)) • h) θ) q.2‖ₑ)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) := by
  have hC := hG.nonneg
  let H := |t| * ‖h‖
  have hH : 0 ≤ H := by positivity
  let K := 2*C^2*H*(1+H)
  let u := fun i => rootEntropy (S i) (b i)
  have hu (i) : 0 ≤ u i := root_nonneg _ _
  have e₁ : Tendsto (fun i => b i*u i) l (𝓝 0) := by
    refine tendsto_real hr.square_entropy ?_ ?_
    · filter_upwards [hr.radius_pos] with i hi using mul_nonneg hi.le (hu i)
    · filter_upwards [hr.radius_pos,hr.wide] with i hi hw
      refine (ofReal_rootEntropy_le_entropyIntegral _ hi.le).trans ?_
      have := mul_le_mul_left (ENNReal.one_le_ofReal.mpr hw) (entropyIntegral (S i) (b i))
      rwa [one_mul] at this
  have e₂ : Tendsto (fun i => (b i*u i+b i)*(1+K^2/2)) l (𝓝 0) := by
    simpa using (e₁.add hr.radius).mul_const (1+K^2/2)
  have e₃ : Tendsto (fun i => ENNReal.ofReal ((b i*u i+b i)*(1+K^2/2))+12*ENNReal.ofReal (4*C^2*(1+H))*
      (ENNReal.ofReal (√(n i)*b i)*entropyIntegral (S i) (b i))) l (𝓝 0) := by
    have h₁ := ENNReal.tendsto_ofReal e₂
    have h₂ := ENNReal.Tendsto.const_mul (a := 12*ENNReal.ofReal (4*C^2*(1+H))) hr.square_entropy
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    simpa using h₁.add h₂
  refine tendsto_iSup_eNorm (Z := fun i θ => centeredSum Λ (squareGap G θ₀ ((t/√(n i)) • h) θ)) e₃
      ?_
  filter_upwards [hr.radius_pos,hr.wide,hr.size.eventually_gt_atTop 0,hr.near,
    hr.square_entropy.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hw hn h₁ h₃ hS
  have hq : 0 < √(n i) := sqrt_pos.mpr hn
  have hJ : entropyIntegral (S i) (b i) ≠ ∞ := fun hh => by
    rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h₃
    exact lt_irrefl _ h₃
  have hv : 0 < u i+1 := by linarith [hu i]
  have ha : 0 < (u i+1)/b i := by positivity
  have hs : ‖(t/√(n i)) • h‖ ≤ H*b i := by
    rw [shift_norm,div_le_iff₀ hq]
    calc |t| * ‖h‖ = H*1 := (mul_one _).symm
      _ ≤ H*(√(n i)*b i) := mul_le_mul_of_nonneg_left hw hH
      _ = _ := by ring
  obtain ⟨F,hF,h₄,h₅⟩ :=
      hG.exists_centered_row (n := n i) (Λ := Λ) (s := (t/√(n i)) • h) hS hi ha hJ h₁
  refine ⟨F,hF,h₄,h₅.trans (add_le_add ?_ ?_)⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    have h₆ : √(n i)*(2*C^2*‖(t/√(n i)) • h‖*(b i+‖(t/√(n i)) • h‖)) ≤ K*b i := by
      have h₇ : √(n i)*‖(t/√(n i)) • h‖ = H := by
        rw [shift_norm]
        field_simp
        rfl
      calc _ = 2*C^2*(√(n i)*‖(t/√(n i)) • h‖)*(b i+‖(t/√(n i)) • h‖) := by ring
        _ ≤ 2*C^2*H*(b i+H*b i) := by
          rw [h₇]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hs _) (by positivity)
        _ = _ := by simp only [K];ring
    have h₇ := pow_le_pow_left₀ (by positivity) h₆ 2
    have h₈ := log_le_sq_rootEntropy (S i) (b i)
    have h₉ : ((u i+1)/b i)^2*(K*b i)^2/2 = K^2*(u i+1)^2/2 := by field_simp
    have h₁₀ := mul_le_mul_of_nonneg_left h₇ (sq_nonneg ((u i+1)/b i))
    rw [div_le_iff₀ ha]
    have h₁₁ : (b i*u i+b i)*(1+K^2/2)*((u i+1)/b i) = (u i+1)^2*(1+K^2/2) := by field_simp
    rw [h₁₁]
    have h₁₂ := hu i
    change log _ ≤ u i^2 at h₈
    nlinarith
  · have h₆ : √(n i)*(4*C^2*(b i+‖(t/√(n i)) • h‖)) ≤ 4*C^2*(1+H)*(√(n i)*b i) := by
      calc _ ≤ √(n i)*(4*C^2*(b i+H*b i)) := by gcongr
        _ = _ := by ring
    refine (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₆) 12) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    ring

/-- The functional that the direction represents. -/
def pairing (T : E →ₗ[ℝ] X → V) (Λ : Measure X) (h u : E) : ℝ := ∫ x, inner ℝ (T h x) (T u x) ∂Λ

/-- The scaled distance from the functional to the efficient statistic. -/
def scoreGap (T : E →ₗ[ℝ] X → V) (Λ : Measure X) (θ₀ h : E) {n : ℕ} (ω : Fin n → X × V) (θ : E) : ℝ :=
  √n*pairing T Λ h (θ-θ₀)-noiseSum (T h) ω/√n

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [IsProbabilityMeasure Λ] in
theorem noiseSum_eq_neg (T : E →ₗ[ℝ] X → V) (θ₀ h θ : E) (t : ℝ) {k : ℕ} (hk : 0 < (k:ℝ))
    (ω : Fin k → X × V) :
    noiseSum (T ((t/√k) • h)) ω-k*(2*(∫ x, inner ℝ (T ((t/√k) • h) x) (T (θ-θ₀) x) ∂Λ)-
      ∫ x, ‖T ((t/√k) • h) x‖^2 ∂Λ)/2 = -t*scoreGap T Λ θ₀ h ω θ+(∫ x, ‖T h x‖^2 ∂Λ)*t^2/2 := by
  have hq : 0 < √(k:ℝ) := sqrt_pos.mpr hk
  have h₁ : (k:ℝ) = √(k:ℝ)^2 := (sq_sqrt hk.le).symm
  have h₂ (x : X) : T ((t/√k) • h) x = (t/√k) • T h x := by rw [map_smul];rfl
  have h₃ : noiseSum (T ((t/√k) • h)) ω = t/√k*noiseSum (T h) ω := by
    simp only [noiseSum,h₂,inner_smul_right,Finset.mul_sum]
  simp_rw [h₃,h₂,inner_smul_left,norm_smul,mul_pow,integral_const_mul]
  simp only [conj_trivial,norm_eq_abs,sq_abs,scoreGap,pairing]
  set z := √(k:ℝ)
  rw [h₁]
  field_simp
  ring

/-- The log likelihood ratio has a uniform local expansion on the retained set. -/
theorem ForwardMap.exists_eventually_abs_logRatio_le (hG : ForwardMap G T C)
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (t : ℝ) :
    ∃ d : (Σ i, Fin (n i) → X × V) → ℝ, Tendsto d (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) ∧
      ∀ᶠ q in outerLimit l fun i => noiseLaw V Λ (n i), ∀ θ ∈ S q.1,
        |logRatio G θ₀ θ q.2-logRatio G θ₀ (θ-(t/√(n q.1)) • h) q.2-
          (-t*scoreGap T Λ θ₀ h q.2 θ+(∫ x, ‖T h x‖^2 ∂Λ)*t^2/2)| ≤ d q := by
  have hC := hG.nonneg
  let H := |t| * ‖h‖
  have hH : 0 ≤ H := by positivity
  let A := fun q : Σ i, Fin (n i) → X × V => ⨆ θ ∈ S q.1, ‖noiseSum (shiftError G T ((t/√(n q.1)) • h) θ) q.2‖ₑ
  let B := fun q : Σ i, Fin (n i) → X × V => ⨆ θ ∈ S q.1,
    ‖centeredSum Λ (squareGap G θ₀ ((t/√(n q.1)) • h) θ) q.2‖ₑ
  have hA : Tendsto A (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) :=
      hG.tendsto_iSup_eNorm_noiseSum hr t
  have hB : Tendsto B (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) :=
      hG.tendsto_iSup_eNorm_centeredSum hr t
  let c := fun i => 4*C*(1+H)*(n i*(σ i^2+σ i*b i))+2*(n i*(σ i^2+σ i*b i))
  have hc : Tendsto c l (𝓝 0) := by simpa using (hr.bias.const_mul (4*C*(1+H))).add (hr.bias.const_mul 2)
  have hp {p : ι → Prop} (h : ∀ᶠ i in l, p i) : ∀ᶠ q : Σ i, Fin (n i) → X × V in
      outerLimit l fun i => noiseLaw V Λ (n i), p q.1 :=
    eventually_outerLimit (h.mono fun i hi => ae_of_all _ fun _ => hi)
  have hc' : Tendsto (fun q : Σ i, Fin (n i) → X × V => c q.1) (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) :=
    fun U hU => hp (hc hU)
  refine ⟨fun q => (A q).toReal+(B q).toReal/2+c q.1/2,?_,?_⟩
  · have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    have h₂ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
    simpa using (h₁.add (h₂.div_const 2)).add (hc'.div_const 2)
  filter_upwards [hA.eventually (gt_mem_nhds ENNReal.zero_lt_top),hB.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hp hr.radius_pos,hp hr.wide,hp hr.error_pos,hp hr.near,hp (hr.error 0),hp (hr.error t),
    hp (hr.size.eventually_gt_atTop 0)] with q h₁ h₂ hb hw hσ hn he₀ he hk θ hθ
  have hq : 0 < √(n q.1:ℝ) := sqrt_pos.mpr hk
  let s := (t/√(n q.1)) • h
  have hs : ‖s‖ ≤ H*b q.1 := by
    simp only [s]
    rw [shift_norm,div_le_iff₀ hq]
    calc |t| * ‖h‖ = H*1 := (mul_one _).symm
      _ ≤ H*(√(n q.1)*b q.1) := mul_le_mul_of_nonneg_left hw hH
      _ = _ := by ring
  have h₃ : |noiseSum (shiftError G T s θ) q.2| ≤ (A q).toReal := by
    have := ENNReal.toReal_mono h₁.ne (le_iSup₂ (f := fun θ (_ : θ ∈ S q.1) =>
      ‖noiseSum (shiftError G T ((t/√(n q.1)) • h) θ) q.2‖ₑ) θ hθ)
    rwa [toReal_eNorm] at this
  have h₄ : |centeredSum Λ (squareGap G θ₀ s θ) q.2| ≤ (B q).toReal := by
    have := ENNReal.toReal_mono h₂.ne (le_iSup₂ (f := fun θ (_ : θ ∈ S q.1) =>
      ‖centeredSum Λ (squareGap G θ₀ ((t/√(n q.1)) • h) θ) q.2‖ₑ) θ hθ)
    rwa [toReal_eNorm] at this
  have h₅ :=
      hG.abs_integral_squareGap_le_add_norm (Λ := Λ) (s := s) hσ (hn θ hθ) (by simpa using he₀ θ hθ)
        (he θ hθ)
  have h₆ := logRatio_sub_logRatio_eq_noiseSum (Λ := Λ) (G := G) (T := T) θ₀ s θ q.2
  have h₇ := noiseSum_eq_neg (Λ := Λ) T θ₀ h θ t hk q.2
  set I := ∫ x, squareGap G θ₀ s θ x ∂Λ
  set M := 2*(∫ x, inner ℝ (T s x) (T (θ-θ₀) x) ∂Λ)-∫ x, ‖T s x‖^2 ∂Λ
  have h₈ : (n q.1:ℝ)*|I-M| ≤ c q.1 := by
    refine (mul_le_mul_of_nonneg_left h₅ hk.le).trans ?_
    have h₉ : 4*C*(b q.1+‖s‖)*σ q.1 ≤ 4*C*(1+H)*(σ q.1*b q.1) := by
      calc _ ≤ 4*C*(b q.1+H*b q.1)*σ q.1 := by gcongr
        _ = _ := by ring
    have h₁₀ : 0 ≤ 4*C*(1+H)*σ q.1^2 := by positivity
    have h₁₁ : 0 ≤ σ q.1*b q.1 := by positivity
    calc _ ≤ (n q.1:ℝ)*(4*C*(1+H)*(σ q.1^2+σ q.1*b q.1)+2*(σ q.1^2+σ q.1*b q.1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hk.le
      _ = _ := by simp only [c];ring
  have h₉ : logRatio G θ₀ θ q.2-logRatio G θ₀ (θ-s) q.2-
      (-t*scoreGap T Λ θ₀ h q.2 θ+(∫ x, ‖T h x‖^2 ∂Λ)*t^2/2) =
      noiseSum (shiftError G T s θ) q.2-centeredSum Λ (squareGap G θ₀ s θ) q.2/2-n q.1*(I-M)/2 := by
    rw [h₆,← h₇]
    ring
  change |logRatio G θ₀ θ q.2-logRatio G θ₀ (θ-s) q.2-_| ≤ _
  rw [h₉]
  have h₁₀ : |(n q.1:ℝ)*(I-M)| ≤ c q.1 := by rwa [abs_mul,abs_of_pos hk]
  have h₁₁ := abs_le.mp h₁₀
  have h₁₂ := abs_le.mp h₃
  have h₁₃ := abs_le.mp h₄
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end NonparametricBayes.NonlinearInverseProblem
