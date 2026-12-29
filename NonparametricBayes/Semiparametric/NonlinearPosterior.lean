/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PriorRates

/-! # The posterior law of a functional in nonlinear regression
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Theorems 3.7 and 3.8 and Lemma 4.6, journal pp. 3268 and 3275–3277 (PDF pp. 14 and 21–23). The limits are in outer probability under the design and the noise. The first moment off the retained set is controlled by the second prior moment of the functional.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι} {G : E → X → V} {T : E →ₗ[ℝ] X → V}
    {C : ℝ} {Λ : Measure X} [IsProbabilityMeasure Λ] {θ₀ h : E}

omit [BorelSpace E] in
theorem ForwardMap.pairing_integrable (hG : ForwardMap G T C) (h u : E) :
    Integrable (fun x => inner ℝ (T h x) (T u x)) Λ := by
  have hC := hG.nonneg
  have h₁ := hG.linear_measurable h
  have h₂ := hG.linear_measurable u
  refine Integrable.of_bound (by fun_prop) (C*‖h‖*(C*‖u‖)) (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans ?_)
  exact mul_le_mul (hG.linear_bound h x) (hG.linear_bound u x) (norm_nonneg _) (by positivity)

omit [BorelSpace E] in
theorem ForwardMap.pairing_sub (hG : ForwardMap G T C) (h u u' : E) :
    pairing T Λ h (u-u') = pairing T Λ h u-pairing T Λ h u' := by
  rw [pairing,pairing,pairing,← integral_sub (hG.pairing_integrable h u) (hG.pairing_integrable h u')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_sub,Pi.sub_apply,inner_sub_right]

omit [FiniteDimensional ℝ V] [BorelSpace V] [BorelSpace E] in
theorem ForwardMap.abs_pairing_le (hG : ForwardMap G T C) (h u : E) : |pairing T Λ h u| ≤
    C*‖h‖*(C*‖u‖) := by
  have hC := hG.nonneg
  have h₁ := norm_integral_le_of_norm_le_const (μ := Λ) (f := fun x => inner ℝ (T h x) (T u x))
    (C := C*‖h‖*(C*‖u‖)) (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hG.linear_bound h x) (hG.linear_bound u x) (norm_nonneg _) (by positivity)))
  rw [pairing]
  simpa using h₁

theorem ForwardMap.pairing_measurable (hG : ForwardMap G T C) (h : E) : Measurable (pairing T Λ h) := by
  have hC := hG.nonneg
  refine (LipschitzWith.of_dist_le_mul (K := (C*‖h‖*C).toNNReal) fun u u' => ?_).continuous.measurable
  rw [Real.dist_eq,← hG.pairing_sub,dist_eq_norm,coe_toNNReal _ (by positivity),mul_assoc]
  exact hG.abs_pairing_le h _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem measurable_regressionWeight (hG : Measurable (Function.uncurry G)) (θ₀ : E) {k : ℕ}
    (ω : Fin k → X × V) :
    Measurable (regressionWeight G θ₀ ω) := (weight_measurable hG θ₀).comp measurable_prodMk_left

theorem ForwardMap.score_measurable (hG : ForwardMap G T C) (θ₀ h : E) {k : ℕ} (ω : Fin k → X × V) :
    Measurable (scoreGap T Λ θ₀ h ω) :=
  (((hG.pairing_measurable h).comp (measurable_id.sub_const θ₀)).const_mul _).sub_const _

variable {n : ι → ℕ} {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {δ b σ : ι → ℝ} {S : ι → Set E}
    {d D L K : ℝ} {F : (Σ i, Fin (n i) → X × V) → Measure E} [∀ q, IsProbabilityMeasure (F q)]

/-- The posterior computed from the noise. -/
def noisePosterior (G : E → X → V) (θ₀ : E) (μ : ι → Measure E) (F : (Σ i, Fin (n i) → X × V) → Measure E)
    (q : Σ i, Fin (n i) → X × V) : Measure E := weightedUpdate (μ q.1) (regressionWeight G θ₀ q.2) (F q)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] [MeasurableSpace X] [∀ i, IsProbabilityMeasure (μ i)] in
theorem isProbabilityMeasure_noisePosterior (q : Σ i, Fin (n i) → X × V) :
    IsProbabilityMeasure (noisePosterior G θ₀ μ F q) := by
  unfold noisePosterior
  infer_instance
attribute [instance] isProbabilityMeasure_noisePosterior

/-- The posterior mass off the retained set is of smaller order than the evidence bound, Condition 3.5. -/
def Excluded (l : Filter ι) (G : E → X → V) (Λ : Measure X) (θ₀ : E) (n : ι → ℕ) (μ : ι → Measure E)
    (F : (Σ i, Fin (n i) → X × V) → Measure E) (δ : ι → ℝ) (L : ℝ) (S : ι → Set E) : Prop :=
  Tendsto (fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1)ᶜ/
    ENNReal.ofReal (exp (-((L+1)*(n q.1*δ q.1^2))))) (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure Λ]
  [∀ i, IsProbabilityMeasure (μ i)] [∀ q, IsProbabilityMeasure (F q)] in
theorem Excluded.tendsto_measure_noisePosterior_compl (hL : 0 ≤ L)
    (he : Excluded l G Λ θ₀ n μ F δ L S) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1)ᶜ)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le) fun q => ?_
  refine ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    (Or.inl ENNReal.ofReal_ne_top) |>.mpr ?_
  refine mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr ?_))
  have : 0 ≤ (L+1)*(n q.1*δ q.1^2) := by positivity
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure Λ]
  [∀ i, IsProbabilityMeasure (μ i)] in
theorem Excluded.tendsto_measure_noisePosterior (hL : 0 ≤ L) (hS : ∀ i, MeasurableSet (S i))
    (he : Excluded l G Λ θ₀ n μ F δ L S) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1))
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 1) := by
  have h₁ :=
      ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞)))
        (he.tendsto_measure_noisePosterior_compl hL) (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h₁
  refine h₁.congr fun q => ?_
  rw [← prob_compl_eq_one_sub (hS q.1).compl,compl_compl]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [∀ q, IsProbabilityMeasure (F q)] in
theorem eventually_lintegral_regressionWeight_mem_Ioo_zero (hG : Measurable (Function.uncurry G))
    (θ₀ : E) (l : Filter ι) :
    ∀ᶠ q : Σ i, Fin (n i) → X × V in outerLimit l fun i => noiseLaw V Λ (n i),
      (∫⁻ θ, regressionWeight G θ₀ q.2 θ ∂μ q.1) ∈ Ioo (0:ℝ≥0∞) ∞ :=
  eventually_outerLimit (p := fun q : Σ i, Fin (n i) → X × V => (∫⁻ θ, regressionWeight G θ₀ q.2 θ ∂μ q.1) ∈
    Ioo (0:ℝ≥0∞) ∞) (.of_forall fun i => ae_lintegral_regressionWeight_mem_Ioo_zero hG θ₀ (μ i))

/-- The information of the direction. -/
def information (T : E →ₗ[ℝ] X → V) (Λ : Measure X) (h : E) : ℝ≥0 := (∫ x, ‖T h x‖^2 ∂Λ).toNNReal

omit [BorelSpace E] [∀ i, IsProbabilityMeasure (μ i)] in
/-- On the retained set the tilted weight is a multiple of the shifted weight. -/
theorem ForwardMap.exists_eventually_matched_regressionWeight (hG : ForwardMap G T C)
    (hS : ∀ i, MeasurableSet (S i))
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (μ : ι → Measure E) (t : ℝ) :
    ∃ e : (Σ i, Fin (n i) → X × V) → ℝ, Tendsto e (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) ∧
      ∀ᶠ q in outerLimit l fun i => noiseLaw V Λ (n i), matched (μ q.1) (S q.1) (regressionWeight G θ₀ q.2)
        (fun θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h)) (scoreGap T Λ θ₀ h q.2) t
        ((information T Λ h:ℝ)*t^2/2) (e q) := by
  obtain ⟨e,h₁,h₂⟩ := hG.exists_eventually_abs_logRatio_le hr t
  refine ⟨e,h₁,h₂.mono fun q hq => ?_⟩
  filter_upwards [ae_restrict_mem (hS q.1)] with θ hθ
  refine ⟨_,hq θ hθ,?_⟩
  rw [regressionWeight,regressionWeight,expo,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add,information,coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
  congr 2
  ring

variable (hG : ForwardMap G T C) (hK : ∀ θ x, ‖G θ x-G θ₀ x‖ ≤ K) (hS : ∀ i, MeasurableSet (S i))
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (hp : PriorRates l G T Λ θ₀ h n μ δ d D L)
    (he : Excluded l G Λ θ₀ n μ F δ L S)
include hG hK hS hr hp he

omit hK hS hr he hG [BorelSpace E] [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure Λ]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem PriorRates.exponent_nonneg : 0 ≤ L := by
  linarith [hp.mass_nonneg,hp.ball_nonneg,hp.exponent]

/-- The shifted likelihood mass of the retained set tends to one. -/
theorem tendsto_ratioMass (t : ℝ) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V => ratioMass (μ q.1) (S q.1)
    (fun θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h)) (regressionWeight G θ₀ q.2))
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 1) := by
  choose e h₁ h₂ using hG.exists_eventually_matched_regressionWeight hS hr μ
  exact tendsto_retained_ratio (l := outerLimit l fun i => noiseLaw V Λ (n i)) (X := fun _ => E)
    (ρ := fun q : Σ i, Fin (n i) → X × V => μ q.1) (F := F)
    (w := fun q => regressionWeight G θ₀ q.2) (S := fun q => S q.1) (f := fun q => scoreGap T Λ θ₀ h q.2)
    (g := fun t q θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h))
    (τ := fun t q θ => θ-(t/√(n q.1)) • h) (v := information T Λ h) (d := e)
    (fun q => measurable_regressionWeight hG.measurable θ₀ q.2)
    (fun q => hG.score_measurable θ₀ h q.2) (fun q => hS q.1)
    (fun t q => by fun_prop) (fun t q x => by
      rw [neg_div,neg_smul]
      abel) (eventually_lintegral_regressionWeight_mem_Ioo_zero hG.measurable θ₀ l)
        (he.tendsto_measure_noisePosterior hp.exponent_nonneg hS) h₁ h₂
    (shiftTransfer_outerLimit hG.measurable hK hp F) t

/-- The Laplace transforms of the scaled functional on the retained set. -/
theorem tendsto_retained_laplace (t : ℝ) : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
    ∫⁻ θ in S q.1, expo t (scoreGap T Λ θ₀ h q.2 θ) ∂noisePosterior G θ₀ μ F q)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 (ENNReal.ofReal (exp ((information T Λ h:ℝ)*t^2/2)))) := by
  obtain ⟨e,h₁,h₂⟩ := hG.exists_eventually_matched_regressionWeight hS hr μ t
  exact tendsto_lintegral_restrict_weightedUpdate (l := outerLimit l fun i => noiseLaw V Λ (n i))
      (X := fun _ => E)
    (ρ := fun q : Σ i, Fin (n i) → X × V => μ q.1) (F := F)
    (w := fun q => regressionWeight G θ₀ q.2) (S := fun q => S q.1) (f := fun q => scoreGap T Λ θ₀ h q.2)
    (h := fun q θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h)) (d := e)
    (fun q => measurable_regressionWeight hG.measurable θ₀ q.2)
    (fun q => hG.score_measurable θ₀ h q.2) (fun q => hS q.1)
      (eventually_lintegral_regressionWeight_mem_Ioo_zero hG.measurable θ₀ l) h₁ h₂
    (tendsto_ratioMass hG hK hS hr hp he t)

/-- Theorem 3.7: the posterior law around the efficient statistic is asymptotically normal. -/
theorem tendsto_nonlinear_normal : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
    law (noisePosterior G θ₀ μ F q) (hG.score_measurable (Λ := Λ) θ₀ h q.2))
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 (centered (information T Λ h))) :=
  tendsto_retained_gaussian (l := outerLimit l fun i => noiseLaw V Λ (n i)) (X := fun _ => E)
    (P := fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q) (S := fun q => S q.1)
    (f := fun q => scoreGap T Λ θ₀ h q.2) (v := information T Λ h)
    (fun q => hG.score_measurable θ₀ h q.2) (fun q => hS q.1)
      (he.tendsto_measure_noisePosterior_compl hp.exponent_nonneg)
    (tendsto_retained_laplace hG hK hS hr hp he)

omit hK hS hr hp he [BorelSpace E] [∀ i, IsProbabilityMeasure (μ i)] [∀ q, IsProbabilityMeasure (F q)] in
theorem ForwardMap.lintegral_noiseLaw_le (h : E) {k : ℕ} (hk : 0 < (k:ℝ)) :
    ∫⁻ ω, ‖noiseSum (T h) ω/√k‖ₑ ∂noiseLaw V Λ k ≤ ENNReal.ofReal (2*exp ((C*‖h‖)^2/2)) := by
  have hq : 0 < √(k:ℝ) := sqrt_pos.mpr hk
  have hg := noise_gaussian (V := V) (Λ := Λ) (n := k) (hG.linear_measurable h) (hG.linear_bound h)
  have hm : Measurable (noiseSum (n := k) (T h)) := noiseSum_measurable (hG.linear_measurable h)
  have h₁ (x : ℝ) : ‖x‖ₑ ≤ ENNReal.ofReal (exp x)+ENNReal.ofReal (exp (-x)) := by
    rw [← ofReal_norm,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (abs_le'.mpr ⟨?_,?_⟩)
    · linarith [add_one_le_exp x,exp_pos (-x)]
    · linarith [add_one_le_exp (-x),exp_pos x]
  refine (lintegral_mono fun ω => h₁ _).trans ?_
  rw [lintegral_add_left (by fun_prop)]
  have h₂ : (1/√(k:ℝ))^2*(√(k:ℝ)*(C*‖h‖))^2/2 = (C*‖h‖)^2/2 := by field_simp
  have h₃ := hg (1/√k)
  have h₄ := hg (-(1/√k))
  rw [neg_sq] at h₄
  rw [h₂] at h₃ h₄
  rw [two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine add_le_add ((lintegral_congr fun ω => ?_).trans_le h₃) ((lintegral_congr fun ω => ?_).trans_le h₄)
  · congr 2
    ring
  · congr 2
    ring

omit hG hK hS hr hp he [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
  [∀ i, IsProbabilityMeasure (μ i)] [∀ q, IsProbabilityMeasure (F q)] in
theorem square_mass_le {f : E → ℝ≥0∞} (hf : Measurable f) (Q : Measure E) (B : Set E) :
    (∫⁻ x in B, f x ∂Q)^2 ≤ (∫⁻ x, f x^2 ∂Q)*Q B := by
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict B) Real.HolderConjugate.two_two hf.aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  have h₂ := pow_le_pow_left₀ zero_le h₁ 2
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,Measure.restrict_apply_univ,one_mul] at h₂
  refine h₂.trans ?_
  rw [mul_pow,← ENNReal.rpow_natCast,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,← ENNReal.rpow_mul]
  norm_num
  exact mul_le_mul_left (lintegral_mono' Measure.restrict_le_self le_rfl) _

omit hK hS hr hp he [∀ i, IsProbabilityMeasure (μ i)] [∀ q, IsProbabilityMeasure (F q)] in
/-- The expected second moment under the likelihood is the prior second moment. -/
theorem ForwardMap.weighted_moment (θ₀ h : E) (ρ : Measure E) [IsProbabilityMeasure ρ] (k : ℕ) :
    Measurable (fun ω : Fin k → X × V => ∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2*regressionWeight G θ₀ ω θ ∂ρ) ∧
    ∫⁻ ω, ∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2*regressionWeight G θ₀ ω θ ∂ρ ∂noiseLaw V Λ k =
      ∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2 ∂ρ := by
  have h₁ : Measurable fun θ => ‖pairing T Λ h (θ-θ₀)‖ₑ^2 :=
    ((hG.pairing_measurable h).comp (measurable_id.sub_const θ₀)).eNorm.pow_const 2
  have h₂ : Measurable (Function.uncurry fun (ω : Fin k → X × V) θ =>
      ‖pairing T Λ h (θ-θ₀)‖ₑ^2*regressionWeight G θ₀ ω θ) :=
    (h₁.comp measurable_snd).mul (weight_measurable hG.measurable θ₀)
  refine ⟨h₂.lintegral_prod_right,?_⟩
  rw [lintegral_lintegral_swap h₂.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have h₃ : Measurable fun ω : Fin k → X × V => regressionWeight G θ₀ ω θ :=
    (weight_measurable hG.measurable θ₀).comp measurable_prodMk_right
  rw [lintegral_const_mul _ h₃,lintegral_noiseLaw_eq_one hG.section_measurable,mul_one]

omit hK hS hr hp he [∀ i, IsProbabilityMeasure (μ i)] [∀ q, IsProbabilityMeasure (F q)] in
/-- One row of the bound for the first moment off a set. -/
theorem lintegral_restrict_weightedUpdate_le {k : ℕ} {x L : ℝ} {B : Set E} {ρ Q₀ : Measure E}
    {ω : Fin k → X × V}
    (hq : (∫⁻ θ, regressionWeight G θ₀ ω θ ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hq' : ENNReal.ofReal (exp (-(L*x))) < ∫⁻ θ, regressionWeight G θ₀ ω θ ∂ρ) :
    ∫⁻ θ in B, ‖scoreGap T Λ θ₀ h ω θ‖ₑ ∂weightedUpdate ρ (regressionWeight G θ₀ ω) Q₀ ≤
      (ENNReal.ofReal (k*exp (-x))*(∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2*regressionWeight G θ₀ ω θ ∂ρ)*
        (weightedUpdate ρ (regressionWeight G θ₀ ω) Q₀ B/ENNReal.ofReal (exp (-((L+1)*x)))))^(1/2:ℝ)+
      ENNReal.ofReal (exp (-((L+1)*x)))*‖noiseSum (T h) ω/√k‖ₑ*
        (weightedUpdate ρ (regressionWeight G θ₀ ω) Q₀ B/ENNReal.ofReal (exp (-((L+1)*x)))) := by
  let f := fun θ => ‖pairing T Λ h (θ-θ₀)‖ₑ
  have hf : Measurable f := ((hG.pairing_measurable h).comp (measurable_id.sub_const θ₀)).eNorm
  let Q := weightedUpdate ρ (regressionWeight G θ₀ ω) Q₀
  set N := ∫⁻ θ, ‖pairing T Λ h (θ-θ₀)‖ₑ^2*regressionWeight G θ₀ ω θ ∂ρ with hN
  set R := weightedUpdate ρ (regressionWeight G θ₀ ω) Q₀ B/ENNReal.ofReal (exp (-((L+1)*x))) with hR
  have hw : Measurable (regressionWeight G θ₀ ω) := (weight_measurable hG.measurable θ₀).comp measurable_prodMk_left
  have hQ : Q B = R*ENNReal.ofReal (exp (-((L+1)*x))) :=
    (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top).symm
  have h₆ : ∫⁻ θ in B, ‖scoreGap T Λ θ₀ h ω θ‖ₑ ∂Q ≤
      ENNReal.ofReal √(k)*(∫⁻ θ in B, f θ ∂Q)+‖noiseSum (T h) ω/√(k)‖ₑ*Q B := by
    have h₇ (θ : E) : ‖scoreGap T Λ θ₀ h ω θ‖ₑ ≤ ENNReal.ofReal √(k)*f θ+‖noiseSum (T h) ω/√(k)‖ₑ := by
      refine eNorm_sub_le.trans (add_le_add (le_of_eq ?_) le_rfl)
      rw [eNorm_mul,Real.eNorm_of_nonneg (sqrt_nonneg _)]
    refine (lintegral_mono h₇).trans_eq ?_
    rw [lintegral_add_left (hf.const_mul _),lintegral_const_mul _ hf,lintegral_const,Measure.restrict_apply_univ]
  refine h₆.trans (add_le_add ?_ (le_of_eq ?_))
  · have h₇ : ∫⁻ θ, f θ^2 ∂Q ≤ N/ENNReal.ofReal (exp (-(L*x))) := by
      simp only [Q]
      rw [weightedUpdate,ite_eq_left hq,lintegral_smul_measure,
        lintegral_withDensity_eq_lintegral_mul _ hw (hf.pow_const 2),smul_eq_mul,mul_comm,← div_eq_mul_inv]
      refine (ENNReal.div_le_div_left hq'.le _).trans_eq ?_
      congr 1
      refine lintegral_congr fun θ => ?_
      rw [Pi.mul_apply,mul_comm]
    have h₈ := (square_mass_le hf Q B).trans (mul_le_mul_left h₇ _)
    have h₉ : (ENNReal.ofReal √(k)*∫⁻ θ in B, f θ ∂Q)^2 ≤ ENNReal.ofReal (k*exp (-x))*N*R := by
      rw [mul_pow,← ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
      refine (mul_le_mul_right h₈ _).trans_eq ?_
      have h₁₀ : ENNReal.ofReal (exp (-((L+1)*x)))/ENNReal.ofReal (exp (-(L*x))) =
          ENNReal.ofReal (exp (-x)) := by
        rw [← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
        congr 2
        ring
      rw [hQ,ENNReal.ofReal_mul (Nat.cast_nonneg _),← h₁₀,div_eq_mul_inv,div_eq_mul_inv]
      ring
    have h₁₀ := ENNReal.rpow_le_rpow h₉ (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at h₁₀
    norm_num at h₁₀
    norm_num
    exact h₁₀
  · rw [hQ]
    ring

omit hS hr [∀ q, IsProbabilityMeasure (F q)] in
/-- The first moment off the retained set vanishes. -/
theorem tendsto_outside_mean : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
    ∫⁻ θ in (S q.1)ᶜ, ‖scoreGap T Λ θ₀ h q.2 θ‖ₑ ∂noisePosterior G θ₀ μ F q)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) := by
  let O := outerLimit l fun i => noiseLaw V Λ (n i)
  let x := fun i => n i*δ i^2
  let f := fun θ => ‖pairing T Λ h (θ-θ₀)‖ₑ
  have hf : Measurable f := ((hG.pairing_measurable h).comp (measurable_id.sub_const θ₀)).eNorm
  let N := fun q : Σ i, Fin (n i) → X × V => ∫⁻ θ, f θ^2*regressionWeight G θ₀ q.2 θ ∂μ q.1
  let R := fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1)ᶜ/
    ENNReal.ofReal (exp (-((L+1)*(n q.1*δ q.1^2))))
  have hR : Tendsto R O (𝓝 0) := he
  have hx := tendsto_scale_atTop hp.size hp.rate
  have hL := hp.exponent_nonneg
  obtain ⟨M,hM,hM'⟩ := hp.moment
  have h₁ : Tendsto (fun q : Σ i, Fin (n i) → X × V => ENNReal.ofReal (n q.1*exp (-x q.1))*N q) O (𝓝 0) := by
    refine tendsto_mean (P := fun i => noiseLaw V Λ (n i))
      (f := fun i ω => ENNReal.ofReal (n i*exp (-x i))*∫⁻ θ, f θ^2*regressionWeight G θ₀ ω θ ∂μ i)
      (c := fun i => ENNReal.ofReal (n i*exp (-x i))*M)
      (fun i => (hG.weighted_moment θ₀ h (μ i) (n i)).1.const_mul _) ?_ ?_
    · have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hp.rate) (Or.inr hM)
      simpa using this
    · filter_upwards [hM'] with i hi
      rw [lintegral_const_mul _ (hG.weighted_moment θ₀ h (μ i) (n i)).1]
      exact mul_le_mul_right ((hG.weighted_moment θ₀ h (μ i) (n i)).2.trans_le hi) _
  have h₂ : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
      (ENNReal.ofReal (n q.1*exp (-x q.1))*N q*R q)^(1/2:ℝ)) O (𝓝 0) := by
    have h₃ := ENNReal.Tendsto.mul h₁ (Or.inr ENNReal.zero_ne_top) hR (Or.inr ENNReal.zero_ne_top)
    rw [mul_zero] at h₃
    have h₄ := h₃.ennrpow_const (1/2:ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₄
  have h₃ : Tendsto (fun q : Σ i, Fin (n i) → X × V => ENNReal.ofReal (exp (-((L+1)*x q.1)))*
      ‖noiseSum (T h) q.2/√(n q.1)‖ₑ) O (𝓝 0) := by
    refine tendsto_mean (P := fun i => noiseLaw V Λ (n i))
      (f := fun i ω => ENNReal.ofReal (exp (-((L+1)*x i)))*‖noiseSum (T h) ω/√(n i)‖ₑ)
      (c := fun i => ENNReal.ofReal (exp (-((L+1)*x i)))*ENNReal.ofReal (2*exp ((C*‖h‖)^2/2)))
      (fun i => ((noiseSum_measurable (hG.linear_measurable h)).div_const _).eNorm.const_mul _) ?_ ?_
    · have := ENNReal.Tendsto.mul_const (tendsto_scaled_exp hx (show 0 < L+1 by linarith))
        (Or.inr (ENNReal.ofReal_ne_top (r := 2*exp ((C*‖h‖)^2/2))))
      simpa using this
    · filter_upwards [hp.size.eventually_gt_atTop 0] with i hi
      rw [lintegral_const_mul _ ((noiseSum_measurable (hG.linear_measurable h)).div_const _).eNorm]
      exact mul_le_mul_right (hG.lintegral_noiseLaw_le h hi) _
  have h₄ := ENNReal.Tendsto.mul h₃ (Or.inr ENNReal.zero_ne_top) hR (Or.inr ENNReal.zero_ne_top)
  have h₅ := h₂.add h₄
  rw [mul_zero,add_zero] at h₅
  have hn :=
      eventually_lintegral_regressionWeight_mem_Ioo_zero (V := V) (Λ := Λ) (n := n) (μ := μ)
        hG.measurable θ₀ l
  have hz : ∀ᶠ q : Σ i, Fin (n i) → X × V in O, ENNReal.ofReal (exp (-(L*(n q.1*δ q.1^2)))) <
      ∫⁻ θ, regressionWeight G θ₀ q.2 θ ∂μ q.1 := by
    change Tendsto _ _ _
    simpa only [mem_ofPred_eq,not_lt] using tendsto_measure_noiseLaw_setOf_le (V := V) hG.measurable
        hK hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₅ (.of_forall fun _ => bot_le) ?_
  filter_upwards [hn,hz] with q hq hq'
  exact lintegral_restrict_weightedUpdate_le hG hq hq'

/-- The posterior mean of the functional is close to the efficient statistic, (35). -/
theorem nonlinear_mean : (∀ᶠ q : Σ i, Fin (n i) → X × V in outerLimit l fun i => noiseLaw V Λ (n i),
    Integrable (scoreGap T Λ θ₀ h q.2) (noisePosterior G θ₀ μ F q)) ∧
    Tendsto (fun q : Σ i, Fin (n i) → X × V => ∫ θ, scoreGap T Λ θ₀ h q.2 θ ∂noisePosterior G θ₀ μ F q)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) :=
  eventually_integrable_and_tendsto_integral (fun q => hG.score_measurable θ₀ h q.2)
      (fun q => hS q.1) (he.tendsto_measure_noisePosterior_compl hp.exponent_nonneg)
    (tendsto_retained_laplace hG hK hS hr hp he) (tendsto_outside_mean hG hK hp he)

end NonparametricBayes.NonlinearInverseProblem
