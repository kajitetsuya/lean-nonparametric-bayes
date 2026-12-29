/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalExpansion
public import NonparametricBayes.Semiparametric.RetainedShift

/-! # Evidence bounds for regression with a random design
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Lemma 4.1 and Proposition 4.5, journal pp. 3269–3270 and 3275 (PDF pp. 15–16 and 21). A small negative power of the likelihood ratio has an exponential moment, so the evidence of a ball in the prediction distance is large except with exponentially small probability. The shifted prior is compared with the prior on all measurable sets at once.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {n : ℕ} {G : E → X → V} {T : E →ₗ[ℝ] X → V} {C : ℝ} {θ₀ θ : E}
    {Λ : Measure X} [IsProbabilityMeasure Λ]

/-- The likelihood ratio of a parameter against the truth. -/
def regressionWeight (G : E → X → V) (θ₀ : E) (ω : Fin n → X × V) (θ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (logRatio G θ₀ θ ω))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ratio_measurable (hG : Measurable (Function.uncurry G)) (θ₀ : E) :
    Measurable (Function.uncurry fun (ω : Fin n → X × V) θ => logRatio G θ₀ θ ω) := by
  unfold logRatio
  refine Finset.measurable_sum _ fun i _ => ?_
  have h₁ : Measurable fun p : (Fin n → X × V) × E => G p.2 (p.1 i).1 :=
    hG.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst).fst)
  have h₂ : Measurable fun p : (Fin n → X × V) × E => G θ₀ (p.1 i).1 :=
    (hG.comp measurable_prodMk_left).comp ((measurable_pi_apply i).comp measurable_fst).fst
  have h₃ : Measurable fun p : (Fin n → X × V) × E => (p.1 i).2 :=
    ((measurable_pi_apply i).comp measurable_fst).snd
  have h₄ := (continuous_inner (𝕜 := ℝ)).measurable.comp (h₃.prodMk (h₁.sub h₂))
  exact h₄.sub (((h₁.sub h₂).norm.pow_const 2).div_const 2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weight_measurable (hG : Measurable (Function.uncurry G)) (θ₀ : E) :
    Measurable (Function.uncurry fun (ω : Fin n → X × V) θ => regressionWeight G θ₀ ω θ) :=
  (ratio_measurable hG θ₀).exp.ennreal_ofReal

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- The powers of the likelihood ratio. -/
theorem ratio_moment_eq (hG : ∀ θ, Measurable (G θ)) (θ₀ θ : E) (a : ℝ) :
    expMoment (noiseLaw V Λ n) (logRatio G θ₀ θ) a =
      (∫⁻ x, ENNReal.ofReal (exp ((a^2-a)*‖G θ x-G θ₀ x‖^2/2)) ∂Λ)^n := by
  let D := fun x => G θ x-G θ₀ x
  have hD : Measurable D := (hG θ).sub (hG θ₀)
  refine (sum_moment_eq (Λ := Λ) (n := n) (f := fun p : X × V => inner ℝ p.2 (D p.1)-‖D p.1‖^2/2)
    (by fun_prop) a).trans ?_
  congr 1
  rw [pairLaw,lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have h (e : V) : ENNReal.ofReal (exp (a*(inner ℝ e (D x)-‖D x‖^2/2))) =
      ENNReal.ofReal (exp (a*inner ℝ e (D x)))*ENNReal.ofReal (exp (-(a*(‖D x‖^2/2)))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_stdGaussian_eq,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  simp only [D]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- The likelihood ratio has mean one. -/
theorem lintegral_noiseLaw_eq_one (hG : ∀ θ, Measurable (G θ)) (θ₀ θ : E) :
    ∫⁻ ω, regressionWeight G θ₀ ω θ ∂noiseLaw V Λ n = 1 := by
  have h := ratio_moment_eq (V := V) (Λ := Λ) (n := n) hG θ₀ θ 1
  simp only [expMoment,one_mul,one_pow,sub_self,zero_mul,zero_div,exp_zero,ENNReal.ofReal_one,
    lintegral_const,measure_univ,mul_one] at h
  exact h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
theorem negative_moment_le (hG : ∀ θ, Measurable (G θ)) {K a D : ℝ} (ha : 0 ≤ a)
    (hK : ∀ x, ‖G θ x-G θ₀ x‖ ≤ K) (h : a*(1+a)*K^2 ≤ 2) (hD : ∫ x, ‖G θ x-G θ₀ x‖^2 ∂Λ ≤ D) :
    expMoment (noiseLaw V Λ n) (logRatio G θ₀ θ) (-a) ≤ ENNReal.ofReal (exp (n*(a*(1+a)*D))) := by
  let t := √(a*(1+a))
  have ht : t^2 = a*(1+a) := sq_sqrt (by positivity)
  have h₁ := noise_le (Λ := Λ) (n := n) (t := t) ((hG θ).sub (hG θ₀)) hK (by rwa [ht]) hD
  rw [noise_moment_eq ((hG θ).sub (hG θ₀)),ht] at h₁
  simp only [Pi.sub_apply] at h₁
  rw [ratio_moment_eq hG]
  convert h₁ using 6
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A lower bound for the evidence of a set from a small negative moment. -/
theorem le_negative_evidence {μ : Measure E} {W : Set E} (hf : μ W ≠ ∞) {f : E → ℝ}
    (hm : Measurable f)
    {a b : ℝ} (ha : 0 < a) (h : ∫⁻ x in W, ENNReal.ofReal (exp (f x)) ∂μ ≤ ENNReal.ofReal (exp (-b))*μ W) :
    ENNReal.ofReal (exp (a*b))*μ W ≤ ∫⁻ x in W, ENNReal.ofReal (exp (-a*f x)) ∂μ := by
  have hp (x : E) : ENNReal.ofReal a+1 ≤ ENNReal.ofReal (exp (-(a*b)))*ENNReal.ofReal (exp (-a*f x))+
      ENNReal.ofReal (a*exp b)*ENNReal.ofReal (exp (f x)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add ha.le zero_le_one,← exp_add,mul_assoc,← exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := add_one_le_exp (-(a*b)+-a*f x)
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (b+f x)) ha.le
    nlinarith
  have hm₁ (c : ℝ) : Measurable fun x => ENNReal.ofReal (exp (c*f x)) := by fun_prop
  have hm₂ : Measurable fun x => ENNReal.ofReal (exp (f x)) := by fun_prop
  have h₁ := lintegral_mono (μ := μ.restrict W) hp
  rw [lintegral_const,Measure.restrict_apply_univ,lintegral_add_left ((hm₁ (-a)).const_mul _),
    lintegral_const_mul _ (hm₁ (-a)),lintegral_const_mul _ hm₂,add_mul,one_mul,add_comm] at h₁
  have h₂ : ENNReal.ofReal (a*exp b)*∫⁻ x in W, ENNReal.ofReal (exp (f x)) ∂μ ≤ ENNReal.ofReal a*μ W := by
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have h₃ := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)).mp
    (h₁.trans (add_le_add_right h₂ _))
  refine (mul_le_mul_right h₃ (ENNReal.ofReal (exp (a*b)))).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one,one_mul]

/-- The parameters whose predictions are close to the truth in mean square. -/
def predictionBall (G : E → X → V) (Λ : Measure X) (θ₀ : E) (D : ℝ) : Set E :=
  {θ | ∫ x, ‖G θ x-G θ₀ x‖^2 ∂Λ ≤ D}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem measurableSet_predictionBall (hG : Measurable (Function.uncurry G)) (θ₀ : E) (D : ℝ) :
    MeasurableSet (predictionBall G Λ θ₀ D) := by
  have h : StronglyMeasurable (Function.uncurry fun θ x => ‖G θ x-G θ₀ x‖^2) :=
    ((hG.sub ((hG.comp measurable_prodMk_left).comp measurable_snd)).norm.pow_const 2).stronglyMeasurable
  exact measurableSet_le h.integral_prod_right.measurable measurable_const

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The evidence is exponentially small only with exponentially small probability. -/
theorem ball_evidence_le (hG : Measurable (Function.uncurry G)) {μ : Measure E}
    [IsProbabilityMeasure μ]
    {K a D : ℝ} (ha : 0 < a) (hK : ∀ θ x, ‖G θ x-G θ₀ x‖ ≤ K) (h : a*(1+a)*K^2 ≤ 2)
    (hW : μ (predictionBall G Λ θ₀ D) ≠ 0) (b : ℝ) :
    noiseLaw V Λ n {ω | ∫⁻ θ, regressionWeight G θ₀ ω θ ∂μ ≤
      ENNReal.ofReal (exp (-b))*μ (predictionBall G Λ θ₀ D)} ≤ ENNReal.ofReal (exp (n*(a*(1+a)*D)-a*b)) := by
  let W := predictionBall G Λ θ₀ D
  have hs (θ : E) : Measurable (G θ) := hG.comp measurable_prodMk_left
  have hr := ratio_measurable (n := n) hG θ₀
  have hm : Measurable (Function.uncurry fun (ω : Fin n → X × V) θ =>
      ENNReal.ofReal (exp (-a*logRatio G θ₀ θ ω))) := (hr.const_mul (-a)).exp.ennreal_ofReal
  have h₀ : ENNReal.ofReal (exp (a*b))*μ W ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hW
  have h₁ : ENNReal.ofReal (exp (a*b))*μ W ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine (measure_mono fun ω hω => ?_).trans ((meas_ge_le_lintegral_div
    (hm.lintegral_prod_right (ν := μ.restrict W)).aemeasurable h₀ h₁).trans ?_)
  · exact le_negative_evidence (measure_ne_top _ _) (hr.comp measurable_prodMk_left) ha
      ((setLIntegral_le_lintegral W _).trans hω)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h₂ : ∫⁻ θ in W, ∫⁻ ω, ENNReal.ofReal (exp (-a*logRatio G θ₀ θ ω)) ∂noiseLaw V Λ n ∂μ ≤
      ENNReal.ofReal (exp (n*(a*(1+a)*D)))*μ W := by
    refine (setLIntegral_mono' (measurableSet_predictionBall hG θ₀ D) fun θ hθ =>
      negative_moment_le (V := V) (n := n) hs ha.le (hK θ) h hθ).trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
  refine (ENNReal.div_le_div_right h₂ _).trans_eq ?_
  rw [ENNReal.mul_div_mul_right _ _ hW (measure_ne_top _ _),← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The evidence is positive and finite for almost every noise. -/
theorem ae_lintegral_regressionWeight_mem_Ioo_zero (hG : Measurable (Function.uncurry G)) (θ₀ : E)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂noiseLaw V Λ n, (∫⁻ θ, regressionWeight G θ₀ ω θ ∂μ) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hs (θ : E) : Measurable (G θ) := hG.comp measurable_prodMk_left
  have hw := weight_measurable (n := n) hG θ₀
  have h₁ : ∀ᵐ ω ∂noiseLaw V Λ n, ∫⁻ θ, regressionWeight G θ₀ ω θ ∂μ < ∞ := by
    refine ae_lt_top hw.lintegral_prod_right (ne_top_of_le_ne_top (measure_ne_top μ univ) ?_)
    simpa using evidence_mean_le (ρ := μ) hw (fun θ => (lintegral_noiseLaw_eq_one hs θ₀ θ).le) univ
  filter_upwards [h₁] with ω hω
  refine ⟨pos_iff_ne_zero.mpr fun h => ?_,hω⟩
  have hm : Measurable (regressionWeight G θ₀ ω) := hw.comp measurable_prodMk_left
  rw [lintegral_eq_zero_iff hm] at h
  obtain ⟨θ,hθ⟩ := h.exists
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hθ

section Transfer
variable {ι : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {P : ∀ i, Measure (Y i)}
    [∀ i, SFinite (P i)] {F : Type*} [MeasurableSpace F] {ρ ν : ι → Measure F} [∀ i, IsFiniteMeasure (ρ i)]
    [∀ i, IsFiniteMeasure (ν i)] {w : ∀ i, Y i → F → ℝ≥0∞}

/-- One comparison of the priors controls the shifted mass of all measurable sets at once. -/
theorem eventually_uniform_transfer_le {b : ℝ} {c t : ι → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (h₁ : ∀ i θ, ∫⁻ y, w i y θ ∂P i ≤ 1) (hc : ∀ᶠ i in l, c i ≠ 0 ∧ c i ≠ ∞)
    (h : ∀ᶠ i in l, Comparable (ρ i) (ν i) b (t i))
    (he : Tendsto (fun i => P i {y | ∫⁻ θ, w i y θ ∂ρ i ≤ c i}) l (𝓝 0))
    (ht : Tendsto (fun i => t i/c i) l (𝓝 0)) {κ : ℝ≥0∞} (hκ : κ ≠ 0) (hκ' : κ ≠ ∞) :
    ∀ᶠ q : Σ i, Y i in outerLimit l P, ∀ A : Set F, MeasurableSet A →
      (∫⁻ θ in A, w q.1 q.2 θ ∂ν q.1)/(∫⁻ θ, w q.1 q.2 θ ∂ρ q.1) ≤
        ENNReal.ofReal (exp b)*((∫⁻ θ in A, w q.1 q.2 θ ∂ρ q.1)/∫⁻ θ, w q.1 q.2 θ ∂ρ q.1)+κ := by
  have h₂ : Tendsto (fun i => t i/(κ*c i)) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := κ⁻¹) ht (Or.inr (ENNReal.inv_ne_top.mpr hκ))
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hκ) (Or.inl hκ')]
    ring
  have h₃ := he.add h₂
  rw [add_zero] at h₃
  change Tendsto _ _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃ (.of_forall fun _ => bot_le) ?_
  filter_upwards [hc,h] with i hi hj
  obtain ⟨A₁,_,hA₁,_,ht₁,_,hc₁,_⟩ := hj
  have hk : κ*c i ≠ 0 := mul_ne_zero hκ hi.1
  have hk' : κ*c i ≠ ∞ := ENNReal.mul_ne_top hκ' hi.2
  have hm : P i {y | κ*c i ≤ ∫⁻ θ in A₁, w i y θ ∂ν i} ≤ t i/(κ*c i) :=
    (meas_ge_le_lintegral_div ((hw i).lintegral_prod_right (ν := (ν i).restrict A₁)).aemeasurable hk hk').trans
      (ENNReal.div_le_div_right ((evidence_mean_le (hw i) (h₁ i) A₁).trans ht₁) _)
  have hf : ∀ᵐ y ∂P i, ∫⁻ θ, w i y θ ∂ρ i < ∞ := by
    refine ae_lt_top (hw i).lintegral_prod_right (ne_top_of_le_ne_top (measure_ne_top (ρ i) univ) ?_)
    simpa using evidence_mean_le (ρ := ρ i) (hw i) (h₁ i) univ
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add_right hm _))
  filter_upwards [hf] with y hy hn
  by_contra hh
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hh
  obtain ⟨h₄,h₅⟩ := hh
  apply hn
  intro A hA
  have hZ : ∫⁻ θ, w i y θ ∂ρ i ≠ 0 := (bot_le.trans_lt h₄).ne'
  refine ENNReal.div_le_of_le_mul ?_
  rw [add_mul,mul_assoc,ENNReal.div_mul_cancel hZ hy.ne]
  have h₆ : (ν i).restrict A ≤ ENNReal.ofReal (exp b) • (ρ i).restrict A+(ν i).restrict A₁ := by
    refine (Measure.restrict_mono_measure hc₁ A).trans ?_
    rw [Measure.restrict_add,Measure.restrict_smul]
    exact add_le_add le_rfl Measure.restrict_le_self
  refine (lintegral_mono' h₆ le_rfl).trans ?_
  rw [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]
  exact add_le_add le_rfl (h₅.le.trans (mul_le_mul_right h₄.le κ))

end Transfer

end NonparametricBayes.NonlinearInverseProblem
