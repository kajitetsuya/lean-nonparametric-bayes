/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ExpansionLimit
public import NonparametricBayes.Semiparametric.CameronMartin

/-! # Prior conditions for nonlinear regression
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Conditions 3.4 and 3.5, Lemma 4.1, and Proposition 4.5, journal pp. 3266, 3269–3270, and 3275 (PDF pp. 12, 15–16, and 21). The evidence exponent is any number above the sum of the mass exponent and the radius constant. The prior enters the shift only through a comparison with its translate. Gaussian priors satisfy it.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

section Limits
variable {ι : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {P : ∀ i, Measure (Y i)}

/-- Nonnegative variables with vanishing means vanish in outer probability. -/
theorem tendsto_mean {f : ∀ i, Y i → ℝ≥0∞} {c : ι → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ i in l, ∫⁻ y, f i y ∂P i ≤ c i) :
    Tendsto (fun q : Σ i, Y i => f q.1 q.2) (outerLimit l P) (𝓝 0) := by
  refine outerLimit_zero_iff.mpr fun ε hε => ?_
  let κ := min ε 1
  have hκ : κ ≠ 0 := (lt_min hε one_pos).ne'
  have hκ' : κ ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have h₁ : Tendsto (fun i => c i/κ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hc (Or.inr hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with i hi
  refine (measure_mono fun y hy => ?_).trans ((meas_ge_le_lintegral_div (hf i).aemeasurable hκ hκ').trans
    (ENNReal.div_le_div_right hi _))
  exact (min_le_left ε 1).trans hy

/-- A property of the index holds in outer probability. -/
theorem index_limit {p : ι → Prop} (h : ∀ᶠ i in l, p i) : ∀ᶠ q : Σ i, Y i in outerLimit l P, p q.1 :=
  eventually_outerLimit (h.mono fun _ hi => ae_of_all _ fun _ => hi)

variable {E : Type*} [MeasurableSpace E] {ρ : ι → Measure E} [∀ i, IsProbabilityMeasure (ρ i)]
    {w : ∀ i, Y i → E → ℝ≥0∞} {ζ τ : ι → E → E}

/-- A comparison of the prior with its image under a shift carries the posterior mass to the shift. -/
theorem shift_transfer [∀ i, SFinite (P i)] (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (h₁ : ∀ i θ, ∫⁻ y, w i y θ ∂P i ≤ 1) (hζ : ∀ i, Measurable (ζ i)) (hτ : ∀ i, Measurable (τ i))
    (hi : ∀ i x, τ i (ζ i x) = x)
    (hn : ∀ᶠ i in l, ∀ᵐ y ∂P i, (∫⁻ x, w i y x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (h : ∀ b : ℝ, 0 < b → ∃ c t : ι → ℝ≥0∞, (∀ᶠ i in l, c i ≠ 0 ∧ c i ≠ ∞) ∧
      (∀ᶠ i in l, Comparable (ρ i) ((ρ i).map (ζ i)) b (t i)) ∧
      Tendsto (fun i => P i {y | ∫⁻ θ, w i y θ ∂ρ i ≤ c i}) l (𝓝 0) ∧
      Tendsto (fun i => t i/c i) l (𝓝 0))
    (F : (Σ i, Y i) → Measure E) [∀ q, IsProbabilityMeasure (F q)] :
    ShiftTransfer (outerLimit l P) (fun q : Σ i, Y i => weightedUpdate (ρ q.1) (w q.1 q.2) (F q)) (fun q => ρ q.1)
      (fun q => w q.1 q.2) (fun q x => w q.1 q.2 (ζ q.1 x)) (fun q => τ q.1) := by
  have (i : ι) := isProbabilityMeasure_map (ρ i) (hζ i).aemeasurable
  have hs (q : Σ i, Y i) : Measurable (w q.1 q.2) := (hw q.1).comp measurable_prodMk_left
  have hq := eventually_outerLimit (p := fun q : Σ i, Y i => (∫⁻ x, w q.1 q.2 x ∂ρ q.1) ∈ Ioo (0:ℝ≥0∞) ∞) hn
  have he (q : Σ i, Y i) {A : Set E} (hA : MeasurableSet A) :
      (∫⁻ θ in τ q.1 ⁻¹' A, w q.1 q.2 θ ∂(ρ q.1).map (ζ q.1))/(∫⁻ θ, w q.1 q.2 θ ∂ρ q.1) =
        ratioMass (ρ q.1) A (fun x => w q.1 q.2 (ζ q.1 x)) (w q.1 q.2) := by
    rw [ratioMass,setLIntegral_map ((hτ q.1) hA) (hs q) (hζ q.1)]
    have h₂ : ζ q.1 ⁻¹' (τ q.1 ⁻¹' A) = A := by
      ext x
      simp only [mem_preimage,hi]
    rw [h₂]
  have key {B : (Σ i, Y i) → Set E} (hB : ∀ q, MeasurableSet (B q))
      (h₀ : Tendsto (fun q : Σ i, Y i => weightedUpdate (ρ q.1) (w q.1 q.2) (F q) (τ q.1 ⁻¹' B q)) (outerLimit l P) (𝓝 0)) :
      Tendsto (fun q : Σ i, Y i => ratioMass (ρ q.1) (B q) (fun x => w q.1 q.2 (ζ q.1 x)) (w q.1 q.2))
        (outerLimit l P) (𝓝 0) := by
    obtain ⟨c,t,hc,hd,hz,ht⟩ := h 1 one_pos
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    let κ := min (ε/2) 1
    have hκ : κ ≠ 0 := (lt_min (ENNReal.half_pos hε.ne') one_pos).ne'
    have hκ' : κ ≠ ∞ := ((min_le_right _ 1).trans_lt ENNReal.one_lt_top).ne
    have h₂ := eventually_uniform_transfer_le hw h₁ hc hd hz ht hκ hκ'
    have h₃ : Tendsto (fun q : Σ i, Y i => ENNReal.ofReal (exp 1)*
        weightedUpdate (ρ q.1) (w q.1 q.2) (F q) (τ q.1 ⁻¹' B q)) (outerLimit l P) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (exp 1)) h₀ (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [h₂,hq,ENNReal.tendsto_nhds_zero.mp h₃ (ε/2) (ENNReal.half_pos hε.ne')] with q h₄ h₅ h₆
    have h₇ := h₄ _ ((hτ q.1) (hB q))
    rw [he q (hB q),← weightedUpdate_apply h₅ ((hτ q.1) (hB q)) (F := F q)] at h₇
    exact h₇.trans ((add_le_add h₆ (min_le_left _ _)).trans_eq (ENNReal.add_halves ε))
  refine fun B hB => ⟨key hB,fun h₀ => ?_⟩
  have h₂ : Tendsto (fun q : Σ i, Y i => weightedUpdate (ρ q.1) (w q.1 q.2) (F q) (τ q.1 ⁻¹' (B q)ᶜ)) (outerLimit l P) (𝓝 0) := by
    have h₃ (q : Σ i, Y i) : weightedUpdate (ρ q.1) (w q.1 q.2) (F q) (τ q.1 ⁻¹' (B q)ᶜ) =
        1-weightedUpdate (ρ q.1) (w q.1 q.2) (F q) (τ q.1 ⁻¹' B q) := by
      rw [preimage_compl,prob_compl_eq_one_sub ((hτ q.1) (hB q))]
    simp_rw [h₃]
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h₀ (Or.inl ENNReal.one_ne_top)
  have h₃ := key (fun q => (hB q).compl) h₂
  have h₄ :=
      tendsto_evidence_ratio (l := l) (P := P) (ρ := ρ) (ν := fun i => (ρ i).map (ζ i)) hw h₁ h
  have h₅ := ENNReal.Tendsto.sub h₄ h₃ (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h₅
  refine h₅.congr' ?_
  filter_upwards [h₃.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with q h₆
  have h₇ := he q MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ] at h₇
  rw [h₇]
  refine (ENNReal.eq_sub_of_add_eq h₆.ne ?_).symm
  rw [ratioMass,ratioMass,ratioMass,← ENNReal.add_div,lintegral_add_compl _ (hB q),Measure.restrict_univ]

end Limits

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]

/-- The conditions on the priors: a rate, a lower bound for the prior mass of prediction balls, bounded
second moments of the functional, and a comparison with the shifted prior. -/
structure PriorRates {ι : Type*} (l : Filter ι) (G : E → X → V) (T : E →ₗ[ℝ] X → V) (Λ : Measure X)
    (θ₀ h : E) (n : ι → ℕ) (μ : ι → Measure E) (δ : ι → ℝ) (d D L : ℝ) : Prop where
  size : Tendsto (fun i => (n i:ℝ)) l atTop
  rate : Tendsto (fun i => n i*exp (-(n i*δ i^2))) l (𝓝 0)
  mass_nonneg : 0 ≤ d
  ball_nonneg : 0 ≤ D
  exponent : d+D < L
  mass : ∀ᶠ i in l, ENNReal.ofReal (exp (-(d*(n i*δ i^2)))) ≤ μ i (predictionBall G Λ θ₀ (D*δ i^2))
  moment : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ᶠ i in l, ∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2 ∂μ i ≤ M
  shift : ∀ t b : ℝ, 0 < b → ∃ r : ι → ℝ≥0∞,
    (∀ᶠ i in l, Comparable (μ i) ((μ i).map fun x => x-(t/√(n i)) • h) b (r i)) ∧
    Tendsto (fun i => r i/ENNReal.ofReal (exp (-(L*(n i*δ i^2))))) l (𝓝 0)

variable {ι : Type*} {l : Filter ι} {G : E → X → V} {T : E →ₗ[ℝ] X → V} {C : ℝ} {Λ : Measure X}
    [IsProbabilityMeasure Λ] {θ₀ h : E} {n : ι → ℕ} {μ : ι → Measure E} {δ : ι → ℝ} {d D L : ℝ}

theorem tendsto_scale_atTop (hn : Tendsto (fun i => (n i:ℝ)) l atTop)
    (h : Tendsto (fun i => n i*exp (-(n i*δ i^2))) l (𝓝 0)) : Tendsto (fun i => n i*δ i^2) l atTop := by
  have h₁ : Tendsto (fun i => exp (-(n i*δ i^2))) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => (exp_pos _).le) ?_
    filter_upwards [hn.eventually_ge_atTop 1] with i hi using le_mul_of_one_le_left (exp_pos _).le hi
  have h₂ := tendsto_exp_comp_nhds_zero.mp h₁
  exact (tendsto_neg_atBot_atTop.comp h₂).congr fun i => neg_neg _

theorem tendsto_scaled_exp {x : ι → ℝ} (hx : Tendsto x l atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => ENNReal.ofReal (exp (-(a*x i)))) l (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop ha))
  simpa using h

/-- The evidence exceeds every slightly smaller exponential, Lemma 4.1. -/
theorem tendsto_measure_noiseLaw_setOf_le [∀ i, IsProbabilityMeasure (μ i)]
    (hG : Measurable (Function.uncurry G)) {K : ℝ}
    (hK : ∀ θ x, ‖G θ x-G θ₀ x‖ ≤ K) (hp : PriorRates l G T Λ θ₀ h n μ δ d D L) :
    Tendsto (fun i => noiseLaw V Λ (n i) {ω | ∫⁻ θ, regressionWeight G θ₀ ω θ ∂μ i ≤
      ENNReal.ofReal (exp (-(L*(n i*δ i^2))))}) l (𝓝 0) := by
  have hd := hp.mass_nonneg
  have hD := hp.ball_nonneg
  have hL : 0 < L-d-D := by linarith [hp.exponent]
  let a := min (1/(K^2+1)) ((L-d-D)/(2*(D+1)))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have h₁ : a*(K^2+1) ≤ 1 := by
    have := min_le_left (1/(K^2+1)) ((L-d-D)/(2*(D+1)))
    exact (le_div_iff₀ (by positivity)).mp this
  have h₂ : a*(2*(D+1)) ≤ L-d-D := by
    have := min_le_right (1/(K^2+1)) ((L-d-D)/(2*(D+1)))
    exact (le_div_iff₀ (by positivity)).mp this
  have hk : a*(1+a)*K^2 ≤ 2 := by
    have h₃ : a ≤ 1 := by nlinarith [mul_nonneg ha.le (sq_nonneg K)]
    have h₄ : a*K^2 ≤ 1 := by linarith
    have h₅ : 0 ≤ a*K^2 := by positivity
    nlinarith
  have hr : 0 < a*(L-d-(1+a)*D) := by
    refine mul_pos ha ?_
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_scaled_exp (tendsto_scale_atTop hp.size hp.rate) hr) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hp.mass] with i hi
  have h₀ : μ i (predictionBall G Λ θ₀ (D*δ i^2)) ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le hi).ne'
  refine (measure_mono fun ω hω => ?_).trans
      ((ball_evidence_le (V := V) (n := n i) (μ := μ i) hG ha hK hk h₀
    ((L-d)*(n i*δ i^2))).trans_eq ?_)
  · have hω' : ∫⁻ θ, regressionWeight G θ₀ ω θ ∂μ i ≤ ENNReal.ofReal (exp (-(L*(n i*δ i^2)))) := hω
    refine hω'.trans ?_
    have h₃ : exp (-(L*(n i*δ i^2))) = exp (-((L-d)*(n i*δ i^2)))*exp (-(d*(n i*δ i^2))) := by
      rw [← exp_add]
      congr 1
      ring
    rw [h₃,ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul_right hi _
  · congr 2
    ring

/-- Shifts of the regression weights inherit the posterior mass. -/
theorem shiftTransfer_outerLimit [BorelSpace E] [∀ i, IsProbabilityMeasure (μ i)]
    (hG : Measurable (Function.uncurry G)) {K : ℝ}
    (hK : ∀ θ x, ‖G θ x-G θ₀ x‖ ≤ K) (hp : PriorRates l G T Λ θ₀ h n μ δ d D L)
    (F : (Σ i, Fin (n i) → X × V) → Measure E) [∀ q, IsProbabilityMeasure (F q)] (t : ℝ) :
    ShiftTransfer (outerLimit l fun i => noiseLaw V Λ (n i))
      (fun q : Σ i, Fin (n i) → X × V => weightedUpdate (μ q.1) (regressionWeight G θ₀ q.2) (F q)) (fun q => μ q.1)
      (fun q => regressionWeight G θ₀ q.2) (fun q θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h))
      (fun q θ => θ-((-t)/√(n q.1)) • h) := by
  have hm (s : ℝ) (i : ι) : Measurable fun θ : E => θ-(s/√(n i)) • h := by fun_prop
  refine shift_transfer (w := fun i => regressionWeight G θ₀) (ζ := fun i θ => θ-(t/√(n i)) • h)
    (τ := fun i θ => θ-((-t)/√(n i)) • h) (fun i => weight_measurable hG θ₀)
    (fun i θ => (lintegral_noiseLaw_eq_one (fun θ => hG.comp measurable_prodMk_left) θ₀ θ).le)
      (hm t) (hm (-t)) (fun i x => ?_)
    (.of_forall fun i => ae_lintegral_regressionWeight_mem_Ioo_zero hG θ₀ (μ i)) (fun b hb => ?_) F
  · rw [neg_div,neg_smul]
    abel
  obtain ⟨r,h₁,h₂⟩ := hp.shift t b hb
  exact ⟨fun i => ENNReal.ofReal (exp (-(L*(n i*δ i^2)))),r,.of_forall fun i =>
    ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).ne',
      ENNReal.ofReal_ne_top⟩,h₁,tendsto_measure_noiseLaw_setOf_le hG hK hp,h₂⟩

/-- Gaussian priors satisfy the comparison when the energy of the shift is small relative to the rate. -/
theorem exists_gaussian_shift [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [∀ i, IsGaussian (μ i)]
    (hc : ∀ i, (∫ x, x ∂μ i) = 0) {f : ι → E → ℝ} (hs : ∀ᶠ i in l, ShiftScore (μ i) h (f i))
    (hn : Tendsto (fun i => (n i:ℝ)) l atTop) (hr : Tendsto (fun i => n i*δ i^2) l atTop)
    (he : Tendsto (fun i => δ i^2*shiftEnergy (μ i) (f i)) l (𝓝 0)) (hL : 0 < L) (t b : ℝ) (hb : 0 < b) :
    ∃ r : ι → ℝ≥0∞, (∀ᶠ i in l, Comparable (μ i) ((μ i).map fun x => x-(t/√(n i)) • h) b (r i)) ∧
      Tendsto (fun i => r i/ENNReal.ofReal (exp (-(L*(n i*δ i^2))))) l (𝓝 0) := by
  let κ := 2*L/b
  have hκ : 0 < κ := by positivity
  let x := fun i => n i*δ i^2
  let e := fun i => shiftEnergy (μ i) fun y => (-(t/√(n i)))*f i y
  have hx (i) : 0 ≤ x i := by positivity
  refine ⟨fun i => shiftTail (e i) b (κ*x i),?_,?_⟩
  · filter_upwards [hs] with i hi
    have h₁ := (hi.smul (-(t/√(n i)))).exists_compare (hc i) b (mul_nonneg hκ.le (hx i))
    have h₂ : (fun x : E => x-(t/√(n i)) • h) = fun x => x+(-(t/√(n i))) • h := by
      funext x
      rw [neg_smul,sub_eq_add_neg]
    rw [h₂]
    exact h₁
  have h₁ : Tendsto (fun i => (κ+κ^2)*t^2*(δ i^2*shiftEnergy (μ i) (f i))/2) l (𝓝 0) := by
    simpa using ((he.const_mul ((κ+κ^2)*t^2)).div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_scaled_exp hr (show 0 < L/2 by positivity)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [h₁.eventually (gt_mem_nhds (show 0 < L/2 by positivity)),hr.eventually_ge_atTop 1,
    hn.eventually_gt_atTop 0] with i hi h₂ h₃
  rw [shiftTail,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have h₄ : e i = t^2/n i*shiftEnergy (μ i) (f i) := by
    simp only [e]
    rw [shiftEnergy_smul,neg_sq,div_pow,sq_sqrt h₃.le]
  have h₅ : κ*x i*e i = κ*t^2*(δ i^2*shiftEnergy (μ i) (f i)) := by
    rw [h₄]
    simp only [x]
    field_simp
  have h₆ := shiftEnergy_nonneg (μ i) (f i)
  have h₇ : 0 ≤ κ*t^2*(δ i^2*shiftEnergy (μ i) (f i)) := by positivity
  have h₈ : κ*x i*(1+κ*x i)*e i/2 ≤ (κ+κ^2)*t^2*(δ i^2*shiftEnergy (μ i) (f i))/2*x i := by
    have h₉ : κ*x i*(1+κ*x i)*e i = κ*t^2*(δ i^2*shiftEnergy (μ i) (f i))*(1+κ*x i) := by
      rw [← h₅]
      ring
    rw [h₉]
    have h₁₀ : κ*t^2*(δ i^2*shiftEnergy (μ i) (f i))*1 ≤ κ*t^2*(δ i^2*shiftEnergy (μ i) (f i))*x i :=
      mul_le_mul_of_nonneg_left h₂ h₇
    linarith
  have h₉ : (κ+κ^2)*t^2*(δ i^2*shiftEnergy (μ i) (f i))/2*x i ≤ L/2*x i :=
    mul_le_mul_of_nonneg_right hi.le (hx i)
  have h₁₀ : κ*x i*b = 2*L*x i := by
    simp only [κ]
    field_simp
  change -(κ*x i*b)+κ*x i*(1+κ*x i)*e i/2-(-(L*x i)) ≤ -(L/2*x i)
  linarith

end NonparametricBayes.NonlinearInverseProblem
