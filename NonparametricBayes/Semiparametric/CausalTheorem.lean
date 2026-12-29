/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalSamples
public import NonparametricBayes.Semiparametric.CausalLimit
public import NonparametricBayes.Semiparametric.RatioClose

/-! # The Bernstein–von Mises theorem for the mean response
Ray and van der Vaart, Annals of Statistics 48 (2020), Theorem 1, pp. 8–9 of the PDF. The prior on the two logits is arbitrary, can change with the sample size, and lives on an arbitrary measurable parameter space. The logits have to be jointly measurable in the parameter and the covariate. The covariate law has a Dirichlet process posterior with an arbitrary finite base measure, and a zero base measure gives the Bayesian bootstrap. The limit is weak convergence of the posterior laws in outer probability. A more general version holds along an arbitrary filter of samples, and the invariance condition can use an approximation of the least favorable direction. The inverse of the probability of a recorded response is bounded, and the true response probability can take any value between zero and one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CausalInference

open FractionalPosterior

variable {Z : Type*}

/-- The probability that the response is missing or recorded, whichever occurred. -/
def recordMass (e : ℝ) : Response → ℝ
  | .missing => 1-e
  | .recorded _ => e

/-- The conditional likelihood of the responses given the covariates, in the logits `ξ` and `η`. -/
def likelihood {n : ℕ} (x : Fin n → Z × Response) (ξ η : Z → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (responseMass (sigmoid (ξ (x i).1)) (sigmoid (η (x i).1)) (x i).2)

/-- The factor of the likelihood that does not involve the response probability. -/
def recordLikelihood {n : ℕ} (x : Fin n → Z × Response) (ξ : Z → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (recordMass (sigmoid (ξ (x i).1)) (x i).2)

theorem recordMass_nonneg {e : ℝ} (he : e ∈ Icc (0:ℝ) 1) (o : Response) : 0 ≤ recordMass e o := by
  cases o
  · exact sub_nonneg.mpr he.2
  · exact he.1

theorem responseMass_eq_recordMass (e y : ℝ) (o : Response) : responseMass e (sigmoid y) o =
    recordMass e o*exp (responseScore o y) := by
  cases o with
  | missing => simp [responseMass,recordMass,responseScore]
  | recorded s => cases s <;> simp [responseMass,recordMass,responseScore,exp_logitScore_eq]

/-- The likelihood factors into a part for the records and a part for the responses. -/
theorem likelihood_eq_recordLikelihood {n : ℕ} (x : Fin n → Z × Response) (ξ η : Z → ℝ) :
    likelihood x ξ η = recordLikelihood x ξ*ENNReal.ofReal (exp (responseLog η x)) := by
  have h (z : Z) : sigmoid (ξ z) ∈ Icc (0:ℝ) 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
  simp only [likelihood,recordLikelihood,responseMass_eq_recordMass,responseLog,exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_mul (recordMass_nonneg (h _) _)

theorem likelihood_pos {n : ℕ} (x : Fin n → Z × Response) (ξ η : Z → ℝ) : 0 < likelihood x ξ η := by
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr ?_).ne')
  have h (y : ℝ) : 0 < sigmoid y ∧ sigmoid y < 1 := ⟨sigmoid_pos _,sigmoid_lt_one _⟩
  have h₁ := h (ξ (x i).1)
  have h₂ := h (η (x i).1)
  match (x i).2 with
  | .missing => exact sub_pos.mpr h₁.2
  | .recorded true => exact mul_pos h₁.1 h₂.1
  | .recorded false => exact mul_pos h₁.1 (sub_pos.mpr h₂.2)

theorem likelihood_le_one {n : ℕ} (x : Fin n → Z × Response) (ξ η : Z → ℝ) : likelihood x ξ η ≤ 1 := by
  refine Finset.prod_le_one fun i _ => ENNReal.ofReal_le_one.mpr ?_
  have h (y : ℝ) : 0 ≤ sigmoid y ∧ sigmoid y ≤ 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
  have h₁ := h (ξ (x i).1)
  have h₂ := h (η (x i).1)
  match (x i).2 with
  | .missing => exact sub_le_self _ h₁.1
  | .recorded true => exact (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2
  | .recorded false => exact (mul_le_of_le_one_left (sub_nonneg.mpr h₂.2) h₁.2).trans (sub_le_self _ h₂.1)

variable [MeasurableSpace Z]

theorem measurable_recordLikelihood {Θ : Type*} [MeasurableSpace Θ] {ξ : Θ → Z → ℝ} (hξ : Measurable (Function.uncurry ξ)) {n : ℕ}
    (x : Fin n → Z × Response) : Measurable fun θ => recordLikelihood x (ξ θ) := by
  refine Finset.measurable_fun_prod _ fun i _ => Measurable.ennreal_ofReal ?_
  have h : Measurable fun θ => sigmoid (ξ θ (x i).1) := continuous_sigmoid.measurable.comp (hξ.comp measurable_prodMk_right)
  match (x i).2 with
  | .missing => exact h.const_sub 1
  | .recorded _ => exact h

/-- The posterior of the logits. The likelihood is positive and bounded, so the last argument of `weightedUpdate` plays no role. -/
def logitPosterior {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ) (ξ η : Θ → Z → ℝ) {n : ℕ} (x : Fin n → Z × Response) : Measure Θ :=
  weightedUpdate ρ (fun θ => likelihood x (ξ θ) (η θ)) ρ

omit [MeasurableSpace Z] in
theorem isProbabilityMeasure_logitPosterior {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ)
    [IsProbabilityMeasure ρ] (ξ η : Θ → Z → ℝ) {n : ℕ}
    (x : Fin n → Z × Response) : IsProbabilityMeasure (logitPosterior ρ ξ η x) := by
  unfold logitPosterior
  infer_instance

attribute [instance] isProbabilityMeasure_logitPosterior

theorem evidence_mem {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ξ η : Θ → Z → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (hη : Measurable (Function.uncurry η)) {n : ℕ} (x : Fin n → Z × Response) : (∫⁻ θ, likelihood x (ξ θ) (η θ) ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hm : Measurable fun θ => likelihood x (ξ θ) (η θ) := by
    simp only [likelihood_eq_recordLikelihood]
    exact measurable_causalWeight (measurable_recordLikelihood hξ x) hη x
  refine ⟨?_,((lintegral_mono fun θ => likelihood_le_one x _ _).trans_eq (by simp)).trans_lt ENNReal.one_lt_top⟩
  rw [lintegral_pos_iff_support hm]
  have h : Function.support (fun θ => likelihood x (ξ θ) (η θ)) = univ := eq_univ_of_forall fun θ => (likelihood_pos x _ _).ne'
  rw [h,measure_univ]
  exact zero_lt_one

variable {F : Measure Z} [IsProbabilityMeasure F] {a b : Z → ℝ} {A : ℝ}

/-- The efficient variance of the mean response. -/
def efficientVariance (F : Measure Z) (a b : Z → ℝ) : ℝ := ∫ z, a z*(b z*(1-b z)) ∂F+variance b F

omit [IsProbabilityMeasure F] in
theorem efficientVariance_nonneg (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) : 0 ≤ efficientVariance F a b :=
  add_nonneg (integral_nonneg fun z => mul_nonneg (zero_le_one.trans (ha₁ z).1) (mul_nonneg (hb₁ z).1 (sub_nonneg.mpr (hb₁ z).2)))
    (variance_nonneg _ _)

omit [MeasurableSpace Z] in
/-- A small change of the log likelihood changes the likelihood by a factor close to one. -/
theorem likelihood_le {n : ℕ} {x : Fin n → Z × Response} {ξ η η' : Z → ℝ} {ε : ℝ}
    (h : |responseLog η x-responseLog η' x| ≤ ε) :
    likelihood x ξ η ≤ ENNReal.ofReal (exp ε)*likelihood x ξ η' := by
  rw [likelihood_eq_recordLikelihood,likelihood_eq_recordLikelihood,mul_left_comm,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [(abs_le.mp h).2]))) _

section Filter
variable {I : Type*} {l : Filter I} {α : Measure Z} [IsFiniteMeasure α] {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)] {ρ : ∀ i, Measure (Θ i)}
  [∀ i, IsProbabilityMeasure (ρ i)] {ξ η : ∀ i, Θ i → Z → ℝ} {H : ∀ i, Set (Θ i)} {N : I → ℕ} {x : ∀ i, Fin (N i) → Z × Response}
  {Q : I → Measure (ProbabilityMeasure Z)} [∀ i, IsProbabilityMeasure (Q i)] {c : I → ℝ} {d : I → Z → ℝ}

/-- The Bernstein–von Mises theorem along a filter of samples. The invariance condition uses the direction `d i`. For each `t`, the log likelihoods shifted along `d i` and along `a` differ by a uniformly small amount on `H i`. The ratio in the invariance condition divides by the integral over the whole parameter space. The function `a` has to be measurable for `efficientVariance` to have its meaning. -/
theorem tendsto_causal_filter (hN : Tendsto N l atTop) (ha₁ : ∀ z, a z ∈ Icc 1 A)
    (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hξ : ∀ i, Measurable (Function.uncurry (ξ i))) (hη : ∀ i, Measurable (Function.uncurry (η i))) (hH : ∀ i, MeasurableSet (H i))
    (hQ : ∀ᶠ i in l, IsDirichletProcess (α+∑ j, Measure.dirac (x i j).1) (Q i))
    (hs : ∀ ε, 0 < ε → ∀ᶠ i in l, CenteredSample F a b ε (∫ z, a z*(b z*(1-b z)) ∂F) (c i) (x i))
    (hr : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ θ ∈ H i, Retained F a b ε (x i) (η i θ))
    (hmass : Tendsto (fun i => logitPosterior (ρ i) (ξ i) (η i) (x i) (H i)) l (𝓝 1))
    (hd : ∀ t ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ ∈ H i,
      |responseLog (shiftedLogit a (N i) t (η i θ)) (x i)-responseLog (shiftedLogit (d i) (N i) t (η i θ)) (x i)| ≤ ε)
    (hshift : ∀ t : ℝ, Tendsto (fun i => ratioMass (ρ i) (H i) (fun θ => likelihood (x i) (ξ i θ) (shiftedLogit (d i) (N i) t (η i θ)))
      (fun θ => likelihood (x i) (ξ i θ) (η i θ))) l (𝓝 1)) :
    Tendsto (fun i => law ((logitPosterior (ρ i) (ξ i) (η i) (x i)).prod (Q i))
      (((measurable_meanResponse (hη i)).sub_const (c i)).const_mul √(N i))) l (𝓝 (centered (efficientVariance F a b).toNNReal)) := by
  have hz : Tendsto (fun i => 1/((N i:ℝ)+1)) l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  obtain ⟨δ,hδ,hδ₁⟩ := BoundedMeans.exists_tolerance (l := l)
    (p := fun i ε => CenteredSample F a b ε (∫ z, a z*(b z*(1-b z)) ∂F) (c i) (x i) ∧ ∀ θ ∈ H i, Retained F a b ε (x i) (η i θ))
    (fun ε hε => (hs ε hε).and (hr ε hε))
    (fun p ε ε' h h₁ => ⟨h₁.1.mono h,fun θ hθ => (h₁.2 θ hθ).mono ((abs_nonneg _).trans h₁.1.information) h⟩) hz (.of_forall fun p => by positivity)
  have hw (i : I) (η : Θ i → Z → ℝ) : (fun θ => likelihood (x i) (ξ i θ) (η θ)) = causalWeight (fun θ => recordLikelihood (x i) (ξ i θ)) η (x i) :=
    funext fun θ => likelihood_eq_recordLikelihood _ _ _
  have he (i : I) := evidence_mem (ρ := ρ i) (hξ i) (hη i) (x i)
  have hr' (t : ℝ) :=
      tendsto_ratioMass (g := fun i θ => likelihood (x i) (ξ i θ) (shiftedLogit a (N i) t (η i θ)))
        hH (hshift t) fun ε hε => by
    filter_upwards [hd t ε hε] with i hi θ hθ
    exact ⟨likelihood_le (hi θ hθ),likelihood_le (by rw [abs_sub_comm]; exact hi θ hθ)⟩
  simp only [hw] at he hr'
  have h :=
      tendsto_causal (G := ρ) (v := (efficientVariance F a b).toNNReal) hN hQ hη
        (fun i => measurable_recordLikelihood (hξ i) (x i)) hH
    (fun z => abs_le.mpr ⟨by linarith [(ha₁ z).1,(ha₁ z).2],(ha₁ z).2⟩) hb hb₁ hδ
    (hδ₁.mono fun _ h => h.1) (hδ₁.mono fun _ h => h.2) (.of_forall he) (by simpa only [logitPosterior,hw] using hmass) hr'
    (Real.coe_toNNReal _ (efficientVariance_nonneg ha₁ hb₁))
  simpa only [logitPosterior,hw] using h

end Filter

variable {α : Measure Z} [IsFiniteMeasure α] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {ρ : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (ρ n)]
  {ξ η : ∀ n, Θ n → Z → ℝ} {H : ∀ n, Set (Θ n)} {Q : (Σ n : ℕ, Fin n → Z × Response) → Measure (ProbabilityMeasure Z)}
  [∀ p, IsProbabilityMeasure (Q p)] {c : (Σ n : ℕ, Fin n → Z × Response) → ℝ}

/-- Theorem 1 of Ray and van der Vaart. The four conditions on the prior are (3.3), (3.4), (3.5), and (3.6), and the center satisfies (2.6). -/
theorem causal_bernstein_von_mises (ha : Measurable a) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hξ : ∀ n, Measurable (Function.uncurry (ξ n))) (hη : ∀ n, Measurable (Function.uncurry (η n))) (hH : ∀ n, MeasurableSet (H n))
    (hQ : ∀ᶠ p in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb), IsDirichletProcess (α+∑ i, Measure.dirac (p.2 i).1) (Q p))
    (hmass : Tendsto (fun p : Σ n : ℕ, Fin n → Z × Response => logitPosterior (ρ p.1) (ξ p.1) (η p.1) p.2 (H p.1))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb) (𝓝 1))
    (hdist : UniformDistance F b η H) (hproc : UniformProcess F b η H)
    (hshift : ∀ t : ℝ, Tendsto (fun p : Σ n : ℕ, Fin n → Z × Response =>
      (∫⁻ θ in H p.1, likelihood p.2 (ξ p.1 θ) (shiftedLogit a p.1 t (η p.1 θ)) ∂ρ p.1)/∫⁻ θ in H p.1, likelihood p.2 (ξ p.1 θ) (η p.1 θ) ∂ρ p.1)
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb) (𝓝 1))
    (hc : Tendsto (fun p : Σ n : ℕ, Fin n → Z × Response => √p.1*((p.1:ℝ)⁻¹*∑ i, influenceTerm a b (p.2 i)-c p))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb) (𝓝 0)) :
    Tendsto (fun p : Σ n : ℕ, Fin n → Z × Response => law ((logitPosterior (ρ p.1) (ξ p.1) (η p.1) p.2).prod (Q p))
      (((measurable_meanResponse (hη p.1)).sub_const (c p)).const_mul √p.1))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb) (𝓝 (centered (efficientVariance F a b).toNNReal)) := by
  set l := outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb
  refine tendsto_causal_filter (l := l) (N := fun p => p.1) (Θ := fun p => Θ p.1)
      (x := fun p => p.2) (ρ := fun p => ρ p.1) (ξ := fun p => ξ p.1)
    (η := fun p => η p.1) (H := fun p => H p.1) (d := fun _ => a) OuterMaps.tendsto_index ha₁ hb hb₁ (fun p => hξ p.1) (fun p => hη p.1)
    (fun p => hH p.1) hQ (fun ε hε => eventually_centeredSample_centered ha₁ hb₁ hc hε)
    (fun ε hε => retained_eventually (fun n θ _ => (hη n).comp measurable_prodMk_left) ha₁ hb₁ hdist hproc hε) hmass
    (fun t ε hε => .of_forall fun p θ _ => by rw [sub_self,abs_zero]; exact hε.le) fun t => ?_
  have h := ENNReal.Tendsto.mul (hshift t) (Or.inl one_ne_zero) hmass (Or.inl one_ne_zero)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hmass.eventually_ne one_ne_zero] with p hp
  have he := evidence_mem (ρ := ρ p.1) (hξ p.1) (hη p.1) p.2
  rw [logitPosterior,weightedUpdate_apply he (hH p.1)] at hp ⊢
  have h₂ : (∫⁻ θ in H p.1, likelihood p.2 (ξ p.1 θ) (η p.1 θ) ∂ρ p.1) ≠ 0 := fun h => hp (by rw [h,ENNReal.zero_div])
  have h₃ : (∫⁻ θ in H p.1, likelihood p.2 (ξ p.1 θ) (η p.1 θ) ∂ρ p.1) ≠ ∞ := ((setLIntegral_le_lintegral _ _).trans_lt he.2).ne
  rw [ratioMass,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_assoc _⁻¹,ENNReal.inv_mul_cancel h₂ h₃,one_mul,← div_eq_mul_inv]

end NonparametricBayes.CausalInference
