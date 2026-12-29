/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxFormulas

/-! # The posterior law in the Cox model
GV (2017), Theorem 13.32, p. 424. The cumulative hazard function has an independent increment prior, given by the points (x,s) of a Poisson process and by independent jumps at fixed times. Observation i has the cumulative hazard multiplier e_i, a function of the parameter and of the covariates. The survival function of observation i is the product of (1-s)^(e_i) over the points of the process.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CoxTheorem
open FinitePoisson HazardSums CensoredData SurvivalDraw KnownJumps ProcessLaw SurvivalConjugacy HazardMarks CoxPosterior CoxFormulas CountableJumps DominatedPosterior

variable {J Θ V : Type*} [Countable J] [MeasurableSpace Θ] [MeasurableSpace V] {n : ℕ} {e : Fin n → Θ × V → ℝ≥0} (he : ∀ i, Measurable (e i))
  {τ : J → ℝ} (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ρ : Kernel ℝ ℝ) [IsSFiniteKernel ρ] (ν : Measure (ℝ × ℝ)) [SFinite ν]

open Classical in
/-- The likelihood of the parameter: the product of exp(-ρ_n) and of the norming constants of the jump laws. -/
def likelihood (e : Fin n → Θ × V → ℝ≥0) (τ : J → ℝ) (B : J → Measure ℝ) (ρ : Kernel ℝ ℝ) (ν : Measure (ℝ × ℝ)) (v : V) (d : Fin n → ℝ × Bool) (θ : Θ) : ℝ≥0∞ :=
  (⨅ K : Finset J, ∏ j ∈ K, norming e (B j) d (θ,v) (τ j))*(expNeg (meanHazard e ν d (θ,v))*∏ i ∈ Finset.univ.filter (Fresh τ d), norming e (ρ (d i).1) d (θ,v) (d i).1)

/-- The posterior law of the parameter and the cumulative hazard process: the parameter has a density proportional to the likelihood, and given the parameter the process has independent increments with the updated intensity and jump laws. -/
theorem lintegral_posterior_eq_lintegral_proportional (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1)
      (h₀ : ∀ x : ℝ, ν {z | z.1 = x} = 0)
        (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂ν ≠ ⊤)
    (Pi : Measure Θ) [SFinite Pi] (θ₀ : Θ) (y₀ : ℝ) (v : V) (d : Fin n → ℝ × Bool) {f : Θ × Measure (ℝ × ℝ) → ℝ≥0∞} (hm : Measurable f) :
    ∫⁻ q, f q ∂posterior Pi θ₀ y₀ τ B ν ρ (measurable_sizes measurable_logJump he) (v,d) =
      ∫⁻ θ, ∫⁻ N, f (θ,N) ∂processLaw (newTimes τ d) (jumpLaws e τ B ρ y₀ d (θ,v)) (ν.withDensity fun z => ENNReal.ofReal (survivalWeight e d (θ,v) z)) ∂proportional Pi (likelihood e τ B ρ ν v d) θ₀ := by
  have h₁ (θ : Θ) : KnownJumps.evidence τ B ρ y₀ ν (scaledJump e) (d,θ,v) =
      likelihood e τ B ρ ν v d θ := evidence_eq e τ B ρ y₀ ν hB hρ hν h₀ d (θ,v)
  have hE := (measurable_evidence τ B ρ y₀ ν (measurable_sizes measurable_logJump he)).comp (measurable_arrange (Θ := Θ) (V := V) (n := n))
  have h₂ : WeightedKernels.normalized (Kernel.const (V × (Fin n → ℝ × Bool)) Pi) hE θ₀ (v,d) = proportional Pi (likelihood e τ B ρ ν v d) θ₀ :=
    (normalized_eq hE θ₀ (v,d)).trans (proportional_congr (ae_of_all _ h₁) θ₀)
  refine (lintegral_mixture Pi hE θ₀ _ (v,d) hm).trans ?_
  rw [h₂]
  refine lintegral_congr fun θ => ?_
  have h₃ : Measurable fun q : (Θ × V) × Measure (ℝ × ℝ) => f (q.1.1,q.2) := hm.comp measurable_forget
  have h₄ : ∫⁻ q, f q ∂covariateDraw y₀ τ B ν ρ (measurable_sizes measurable_logJump he) ((v,d),θ) = ∫⁻ q, f (q.1.1,q.2) ∂draw τ B ρ y₀ ν (measurable_scaledJump e he) (d,θ,v) := by
    rw [covariateDraw,Kernel.comap_apply]
    exact Kernel.lintegral_map _ measurable_forget _ hm
  rw [h₄,draw_eq_prod_dirac e τ B ρ y₀ ν he hB hρ hν hf d (θ,v),lintegral_prod _ h₃.aemeasurable,
      lintegral_dirac' _ h₃.lintegral_prod_right']

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]

/-- GV (2017), Theorem 13.32, p. 424, with fixed jump times in the prior, for covariates and
censoring times of any fixed joint law. The survival functions of the model are given in
`ae_measure_times_Ioi_eq_expNeg` below. A law with a norming constant that is zero or infinite is
replaced by the point mass at θ₀ or y₀. -/
theorem cox_posterior (hτ : Function.Injective τ) (hl : LocallyFinite τ) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1) (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1)
    (Pi : Measure Θ) [IsProbabilityMeasure Pi] (θ₀ : Θ) (y₀ : ℝ) (G : Measure (V × (Fin n → EReal))) [IsProbabilityMeasure G]
    (hG : ∀ᵐ w ∂G, ∀ i, w.2 i ≠ ⊥ ∧ (w.2 i = ⊤ → ∀ᵐ p ∂CountableJumps.prior Pi τ B (α ⊗ₘ ρ), times measurable_logJump he i (w.1,p) {⊤} = 0)) :
    ∃ (Q : Kernel (V × (Fin n → ℝ × Bool)) (Θ × Measure (ℝ × ℝ))) (_ : IsMarkovKernel Q), IsPosterior (CountableJumps.prior Pi τ B (α ⊗ₘ ρ)) (data measurable_logJump he G) Q ∧
      ∀ v d (f : Θ × Measure (ℝ × ℝ) → ℝ≥0∞), Measurable f → ∫⁻ q, f q ∂Q (v,d) =
        ∫⁻ θ, ∫⁻ N, f (θ,N) ∂processLaw (newTimes τ d) (jumpLaws e τ B ρ y₀ d (θ,v)) ((α ⊗ₘ ρ).withDensity fun z => ENNReal.ofReal (survivalWeight e d (θ,v) z)) ∂proportional Pi (likelihood e τ B ρ (α ⊗ₘ ρ) v d) θ₀ := by
  have hν : ∀ᵐ z ∂(α ⊗ₘ ρ), z.2 ∈ Icc (0 : ℝ) 1 := (Measure.ae_compProd_iff (measurable_snd measurableSet_Icc)).mpr (ae_of_all _ hρ)
  exact ⟨posterior Pi θ₀ y₀ τ B (α ⊗ₘ ρ) ρ (measurable_sizes measurable_logJump he),inferInstance,CoxPosterior.isPosterior measurable_logJump he B hτ hl hf Pi θ₀ y₀ G hG,
    fun v d _ hm => lintegral_posterior_eq_lintegral_proportional he B ρ (α ⊗ₘ ρ) hB hρ hν
      SurvivalPosterior.measure_compProd_eq_zero hf Pi θ₀ y₀ v d hm⟩

omit [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] in
/-- The model of the theorem: almost surely under the prior, the survival function of observation i at time t is exp(-e_i L(t)), where L(t) is the sum of -log(1-s) over the points (x,s) with x ≤ t. By `HazardMarks.expNeg_logSize`, a point with a size in the unit interval contributes the factor (1-s)^(e_i). -/
theorem ae_measure_times_Ioi_eq_expNeg (hτ : Function.Injective τ) (hl : LocallyFinite τ)
    (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (Pi : Measure Θ) [SFinite Pi] (i : Fin n) (v : V) (t : ℝ) :
    ∀ᵐ p ∂CountableJumps.prior Pi τ B (α ⊗ₘ ρ), times measurable_logJump he i (v,p) (Ioi (t : EReal)) = expNeg (e i (p.1,v)*through logJump p.2 t) := by
  have hv (j : Fin n) : Measurable fun θ : Θ => e j (θ,v) := (he j).comp measurable_prodMk_right
  have h₁ :=
      HazardModel.isModel (e := fun j θ => e j (θ,v)) measurable_logJump (α ⊗ₘ ρ) hv
        SurvivalPosterior.measure_compProd_eq_zero hτ hl hf Pi B (fun _ => t) i t le_rfl
  refine h₁.mono fun p hp => Eq.trans hp ?_
  exact congrArg expNeg (HazardKernel.through_scaled_eq measurable_logJump (e i (p.1,v)) p.2 t)

end NonparametricBayes.CoxTheorem
