/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalTheorem
public import NonparametricBayes.GaussianProcess.ExchangeUpdate

/-! # A Gaussian perturbation of the prior in one direction
Ray and van der Vaart, Annals of Statistics 48 (2020), prior (3.8) and the proof of Theorem 2, pp. 10 and 16–17 of the PDF. The logit of the response probability is `w+λd`, where `λ` is an independent centered Gaussian variable. A shift of the logit in the direction `d` is a shift of `λ`, and it changes the Gaussian prior by an explicit factor. The logits are jointly measurable in the parameter and the covariate. Otherwise, the prior on `w` is arbitrary, and it can depend on the prior on the propensity score.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CausalInference

open FractionalPosterior RidgeRegression

variable {W Z : Type*}

/-- The logit `w` perturbed by a multiple of the direction `d`. -/
def perturbedLogit (w : W → Z → ℝ) (d : Z → ℝ) (θ : W × ℝ) (z : Z) : ℝ := w θ.1 z+θ.2*d z

theorem shiftedLogit_eq_perturbedLogit (w : W → Z → ℝ) (d : Z → ℝ) (n : ℕ) (t : ℝ) (θ : W × ℝ) :
    shiftedLogit d n t (perturbedLogit w d θ) = perturbedLogit w d (θ.1,θ.2-t/√n) := by
  funext z
  simp only [shiftedLogit,perturbedLogit]
  ring

variable [MeasurableSpace W]

theorem measurable_perturbedLogit [MeasurableSpace Z] {w : W → Z → ℝ} (hw : Measurable (Function.uncurry w)) {d : Z → ℝ} (hd : Measurable d) :
    Measurable (Function.uncurry (perturbedLogit w d)) :=
  (hw.comp (by fun_prop : Measurable fun p : (W × ℝ) × Z => (p.1.1,p.2))).add
    ((measurable_snd.comp measurable_fst).mul (hd.comp measurable_snd))

/-- The change of the Gaussian density under a shift, on a bounded set. -/
theorem abs_logChange_le {v : ℝ≥0} (hv : v ≠ 0) {s c x : ℝ} (hx : |x+s| ≤ c) :
    |logChange (-s) v v x| ≤ (2*c*|s|+s^2)/(2*v) := by
  have hv₀ : (0:ℝ) < v := by positivity
  have h : logChange (-s) v v x = (-2*(x+s)*s+s^2)/(2*v) := by
    have h₁ : (√(2*π*v))⁻¹ ≠ 0 := by positivity
    simp only [logChange,gaussianPDFReal]
    rw [log_mul h₁ (exp_pos _).ne',log_mul h₁ (exp_pos _).ne',log_exp,log_exp]
    field_simp
    ring
  rw [h,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*v)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
  rw [abs_mul,abs_mul,abs_neg,abs_two,abs_of_nonneg (sq_nonneg s)]
  gcongr

/-- A shift of the Gaussian coordinate moves the set and adds the density ratio. -/
theorem perturbed_integral_eq (ρ : Measure W) [SFinite ρ] {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ)
    {S : Set (W × ℝ)} (hS : MeasurableSet S) {g : W × ℝ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ θ in S, g (θ.1,θ.2-s) ∂ρ.prod (gaussianReal 0 v) =
      ∫⁻ θ in {θ | (θ.1,θ.2+s) ∈ S}, ENNReal.ofReal (exp (logChange (-s) v v θ.2))*g θ ∂ρ.prod (gaussianReal 0 v) := by
  let T := {θ : W × ℝ | (θ.1,θ.2+s) ∈ S}
  have hT : MeasurableSet T := (by fun_prop : Measurable fun θ : W × ℝ => (θ.1,θ.2+s)) hS
  have hk : Measurable fun x => ENNReal.ofReal (exp (logChange (-s) v v x)) := by
    unfold logChange
    fun_prop
  have h₁ : (gaussianReal 0 v).map (·-s) = (gaussianReal 0 v).withDensity fun x => ENNReal.ofReal (exp (logChange (-s) v v x)) := by
    rw [gaussianReal_map_sub_const,zero_sub,normalized_change_eq _ hv hv]
  have hG : Measurable (T.indicator g) := hg.indicator hT
  have h₂ (θ : W × ℝ) : S.indicator (fun θ => g (θ.1,θ.2-s)) θ = T.indicator g (θ.1,θ.2-s) := by
    have h : (θ.1,θ.2-s) ∈ T ↔ θ ∈ S := by
      change (θ.1,θ.2-s+s) ∈ S ↔ _
      rw [sub_add_cancel]
    by_cases h' : θ ∈ S
    · rw [indicator_of_mem h',indicator_of_mem (h.mpr h')]
    · rw [indicator_of_notMem h',indicator_of_notMem fun h'' => h' (h.mp h'')]
  rw [← lintegral_indicator hS,← lintegral_indicator hT]
  simp only [h₂]
  have h₃ (θ : W × ℝ) : T.indicator (fun θ => ENNReal.ofReal (exp (logChange (-s) v v θ.2))*g θ) θ =
      ENNReal.ofReal (exp (logChange (-s) v v θ.2))*T.indicator g θ := by
    by_cases h : θ ∈ T
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  simp only [h₃]
  have hG₁ : Measurable fun θ : W × ℝ => T.indicator g (θ.1,θ.2-s) := hG.comp (by fun_prop : Measurable fun θ : W × ℝ => (θ.1,θ.2-s))
  have hG₂ : Measurable fun θ : W × ℝ => ENNReal.ofReal (exp (logChange (-s) v v θ.2))*T.indicator g θ := (hk.comp measurable_snd).mul hG
  rw [lintegral_prod _ hG₁.aemeasurable,lintegral_prod _ hG₂.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h₄ := lintegral_map (μ := gaussianReal 0 v) (f := fun x => T.indicator g (w,x)) (g := (·-s)) (hG.comp measurable_prodMk_left) (by fun_prop)
  have h₅ : Measurable fun x => T.indicator g (w,x) := hG.comp measurable_prodMk_left
  rw [h₁,lintegral_withDensity_eq_lintegral_mul _ hk h₅] at h₄
  exact h₄.symm

variable [MeasurableSpace Z]

/-- On a set where `λ` is bounded by `c`, the invariance ratio and the posterior probability of the shifted set agree up to a factor `exp ε`. The ratio divides by the integral over the whole parameter space, not over the set as in (3.6). -/
theorem ratioMass_le_and_measure_logitPosterior_le {ρ : Measure W} [IsProbabilityMeasure ρ]
    {v : ℝ≥0} (hv : v ≠ 0) {ξ w : W → Z → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (hw : Measurable (Function.uncurry w)) {d : Z → ℝ} (hd : Measurable d) {n : ℕ} (x : Fin n → Z × Response) {S : Set (W × ℝ)}
    (hS : MeasurableSet S) {c : ℝ} (hc : ∀ θ ∈ S, |θ.2| ≤ c) (t : ℝ) {ε : ℝ} (hε : (2*c*|t/√n|+(t/√n)^2)/(2*v) ≤ ε) :
    ratioMass (ρ.prod (gaussianReal 0 v)) S (fun θ => likelihood x (ξ θ.1) (shiftedLogit d n t (perturbedLogit w d θ)))
        (fun θ => likelihood x (ξ θ.1) (perturbedLogit w d θ)) ≤
      ENNReal.ofReal (exp ε)*logitPosterior (ρ.prod (gaussianReal 0 v)) (fun θ => ξ θ.1) (perturbedLogit w d) x {θ | (θ.1,θ.2+t/√n) ∈ S} ∧
    logitPosterior (ρ.prod (gaussianReal 0 v)) (fun θ => ξ θ.1) (perturbedLogit w d) x {θ | (θ.1,θ.2+t/√n) ∈ S} ≤
      ENNReal.ofReal (exp ε)*ratioMass (ρ.prod (gaussianReal 0 v)) S (fun θ => likelihood x (ξ θ.1) (shiftedLogit d n t (perturbedLogit w d θ)))
        (fun θ => likelihood x (ξ θ.1) (perturbedLogit w d θ)) := by
  have hξ₁ : Measurable (Function.uncurry fun θ : W × ℝ => ξ θ.1) := hξ.comp (by fun_prop : Measurable fun p : (W × ℝ) × Z => (p.1.1,p.2))
  have hη := measurable_perturbedLogit hw hd
  have hm : Measurable fun θ : W × ℝ => likelihood x (ξ θ.1) (perturbedLogit w d θ) := by
    simp only [likelihood_eq_recordLikelihood]
    exact measurable_causalWeight (measurable_recordLikelihood hξ₁ x) hη x
  have hT : MeasurableSet {θ : W × ℝ | (θ.1,θ.2+t/√n) ∈ S} := (by fun_prop : Measurable fun θ : W × ℝ => (θ.1,θ.2+t/√n)) hS
  have h₁ := perturbed_integral_eq ρ hv (t/√n) hS hm
  have hb (θ : W × ℝ) (hθ : (θ.1,θ.2+t/√n) ∈ S) :=
      abs_le.mp ((abs_logChange_le hv (hc _ hθ)).trans hε)
  rw [logitPosterior,weightedUpdate_apply (evidence_mem hξ₁ hη x) hT]
  simp only [ratioMass,shiftedLogit_eq_perturbedLogit,← mul_div_assoc]
  rw [h₁]
  refine ⟨ENNReal.div_le_div_right (setLIntegral_factor_le hT fun θ hθ => ?_) _,
      ENNReal.div_le_div_right (setLIntegral_factor_le hT fun θ hθ => ?_) _⟩
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hb θ hθ).2)) _
  · rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal]
    exact one_le_exp (by linarith [(hb θ hθ).1])

omit [MeasurableSpace W] [MeasurableSpace Z] in
/-- Sets that contain the intersection of two sets with probabilities near one have probabilities near one. -/
theorem tendsto_mass_inter {I : Type*} {l : Filter I} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {S T U : ∀ i, Set (X i)} (hT : ∀ i, MeasurableSet (T i)) (h₁ : Tendsto (fun i => μ i (S i)) l (𝓝 1)) (h₂ : Tendsto (fun i => μ i (T i)) l (𝓝 1))
    (h : ∀ᶠ i in l, S i ∩ T i ⊆ U i) : Tendsto (fun i => μ i (U i)) l (𝓝 1) := by
  have h₃ : Tendsto (fun i => μ i (S i)+μ i (T i)-1) l (𝓝 1) := by
    have h := ENNReal.Tendsto.sub (h₁.add h₂) (tendsto_const_nhds (x := (1:ℝ≥0∞))) (Or.inr ENNReal.one_ne_top)
    rwa [ENNReal.add_sub_cancel_right ENNReal.one_ne_top] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ tendsto_const_nhds ?_ (.of_forall fun i => prob_le_one)
  filter_upwards [h] with i hi
  rw [tsub_le_iff_right,← measure_union_add_inter _ (hT i),add_comm]
  exact add_le_add (measure_mono hi) prob_le_one

end NonparametricBayes.CausalInference
