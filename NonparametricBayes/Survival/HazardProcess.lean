/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxTheorem

/-! # Conjugacy of independent increment priors for the cumulative hazard function
GV (2017), Theorem 13.15, p. 409. The cumulative hazard function is H(t), the sum of the sizes s of the points (x,s) with x ≤ t. The survival function is the product of 1-s over the same points. Under a prior with independent increments, the posterior given right censored data has independent increments. The intensity is multiplied by (1-s)^Y(x), and the jumps at the failure times have laws proportional to s^ΔN(x) (1-s)^(Y(x)-ΔN(x)).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.HazardProcess
open FinitePoisson HazardSums CensoredData SurvivalDraw KnownJumps ProcessLaw SurvivalConjugacy HazardMarks HazardKernel HazardModel CoxPosterior CoxFormulas CoxTheorem CountableJumps SurvivalPosterior PosteriorTransfer RandomCensoring

variable {J : Type*} [Countable J] {n : ℕ}

/-- The law of a survival time with the given jumps of the cumulative hazard function. -/
def lifetime : Kernel (Measure (ℝ × ℝ)) EReal := (hazardLaw measurable_logJump).comap (fun N => ((1 : ℝ≥0),N)) measurable_prodMk_left

instance : IsMarkovKernel lifetime := by unfold lifetime; infer_instance

/-- The law of n right censored observations. The survival times are independent, and the censoring times have the joint law G and are independent of the survival times. -/
def censored (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G] : Kernel (Measure (ℝ × ℝ)) (Fin n → ℝ × Bool) := averaged G (recorded fun _ : Fin n => lifetime)

instance (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G] : IsMarkovKernel (censored G) := by unfold censored; infer_instance

/-- The likelihood of a jump of size s at time x. -/
def jumpLikelihood (d : Fin n → ℝ × Bool) (x s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (s^deaths d x*(1-s)^(atRisk d x-deaths d x))

/-- The posterior laws of the jumps at the fixed times and at the new failure times. -/
def posteriorJumps (τ : J → ℝ) (B : J → Measure ℝ) (ρ : Kernel ℝ ℝ) (y₀ : ℝ) (d : Fin n → ℝ × Bool) : J ⊕ New τ d → Measure ℝ :=
  Sum.elim (fun j => proportional (B j) (jumpLikelihood d (τ j)) y₀) fun i => proportional (ρ (d i).1) (jumpLikelihood d (d i).1) y₀

instance (τ : J → ℝ) (B : J → Measure ℝ) (ρ : Kernel ℝ ℝ) (y₀ : ℝ) (d : Fin n → ℝ × Bool) (k : J ⊕ New τ d) : IsProbabilityMeasure (posteriorJumps τ B ρ y₀ d k) := by
  cases k <;> exact inferInstanceAs (IsProbabilityMeasure (proportional _ _ _))

/-- The multipliers without covariates. -/
def noCovariates (_ : Fin n) (_ : Unit × Unit) : ℝ≥0 := 1

theorem measurable_noCovariates (i : Fin n) : Measurable (noCovariates i) := measurable_const

theorem jumpWeight_eq (d : Fin n → ℝ × Bool) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) : ENNReal.ofReal (jumpWeight noCovariates d ((),()) z) = jumpLikelihood d z.1 z.2 :=
  (weight_eq noCovariates d ((),()) hz).symm.trans (weight_one_eq d ((),()) hz)

theorem survivalWeight_eq (d : Fin n → ℝ × Bool) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) : ENNReal.ofReal (survivalWeight noCovariates d ((),()) z) = ENNReal.ofReal ((1-z.2)^(atRisk d z.1-deaths d z.1)) :=
  (tilt_eq noCovariates d ((),()) hz).symm.trans (tilt_one_eq d ((),()) hz)

omit [Countable J] in
theorem jumpLaws_eq (τ : J → ℝ) (B : J → Measure ℝ) (ρ : Kernel ℝ ℝ) (y₀ : ℝ) (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1) (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (d : Fin n → ℝ × Bool) :
    jumpLaws noCovariates τ B ρ y₀ d ((),()) = posteriorJumps τ B ρ y₀ d := by
  funext k
  cases k with
  | inl j => exact proportional_congr ((hB j).mono fun s hs => jumpWeight_eq d (z := (τ j,s)) hs) y₀
  | inr i => exact proportional_congr ((hρ (d i).1).mono fun s hs => jumpWeight_eq d (z := ((d i).1,s)) hs) y₀

theorem deaths_eq_zero {d : Fin n → ℝ × Bool} {x : ℝ} (h : ∀ i, x ≠ (d i).1) : deaths d x = 0 := by
  classical
  rw [deaths,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact fun i _ hi => h i hi.2.symm

theorem intensity_eq {ν : Measure (ℝ × ℝ)} (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1) (h₀ : ∀ x : ℝ, ν {z | z.1 = x} = 0) (d : Fin n → ℝ × Bool) :
    ν.withDensity (fun z => ENNReal.ofReal (survivalWeight noCovariates d ((),()) z)) = ν.withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1) := by
  have h₁ : ∀ᵐ z ∂ν, ∀ i, z.1 ≠ (d i).1 := ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (h₀ (d i).1)
  refine withDensity_congr_ae ?_
  filter_upwards [hν,h₁] with z hz hz'
  rw [survivalWeight_eq d hz,deaths_eq_zero hz',Nat.sub_zero]

theorem prior_map (τ : J → ℝ) (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × ℝ)) [SFinite ν] : (CountableJumps.prior (Measure.dirac ()) τ B ν).map Prod.snd = processLaw τ B ν := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h₁ : Measurable fun q : Unit × Measure (ℝ × ℝ) => f q.2 := hf.comp measurable_snd
  have h₂ : Measurable fun q : Unit × (J → ℝ) × Measure (ℝ × ℝ) => f (jumps τ q.2.1+q.2.2) := h₁.comp (measurable_total τ)
  rw [lintegral_map hf measurable_snd,CountableJumps.prior,lintegral_map h₁ (measurable_total τ),lintegral_prod _ h₂.aemeasurable,lintegral_dirac' _ h₂.lintegral_prod_right',processLaw,lintegral_map hf (measurable_process τ)]

/-- The posterior kernel for the cumulative hazard process. -/
def hazardPosterior (y₀ : ℝ) (τ : J → ℝ) (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × ℝ)) [SFinite ν] (ρ : Kernel ℝ ℝ) [IsSFiniteKernel ρ] : Kernel (Fin n → ℝ × Bool) (Measure (ℝ × ℝ)) :=
  ((posterior (Measure.dirac ()) () y₀ τ B ν ρ (measurable_sizes measurable_logJump measurable_noCovariates)).comap (fun d => ((),d)) measurable_prodMk_left).map Prod.snd

instance (y₀ : ℝ) (τ : J → ℝ) (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × ℝ)) [SFinite ν] (ρ : Kernel ℝ ℝ) [IsSFiniteKernel ρ] : IsMarkovKernel (hazardPosterior (n := n) y₀ τ B ν ρ) := by
  unfold hazardPosterior
  exact Kernel.IsMarkovKernel.map _ measurable_snd

/-- The posterior law is the law of an independent increment process with the updated intensity and jump laws. -/
theorem hazardPosterior_apply (y₀ : ℝ) (τ : J → ℝ) (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × ℝ)) [SFinite ν] (ρ : Kernel ℝ ℝ) [IsSFiniteKernel ρ]
    (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1) (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1) (h₀ : ∀ x : ℝ, ν {z | z.1 = x} = 0) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂ν ≠ ⊤) (d : Fin n → ℝ × Bool) :
    hazardPosterior y₀ τ B ν ρ d = processLaw (newTimes τ d) (posteriorJumps τ B ρ y₀ d) (ν.withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)) := by
  refine Measure.ext_of_lintegral _ fun f hf' => ?_
  have h₁ : Measurable fun q : Unit × Measure (ℝ × ℝ) => f q.2 := hf'.comp measurable_snd
  have h₂ :=
      lintegral_posterior_eq_lintegral_proportional (e := noCovariates (n := n))
        measurable_noCovariates (τ := τ) B ρ ν hB hρ hν h₀ hf (Measure.dirac ()) () y₀ () d h₁
  have h₃ : processLaw (newTimes τ d) (jumpLaws noCovariates τ B ρ y₀ d ((),())) (ν.withDensity fun z => ENNReal.ofReal (survivalWeight noCovariates d ((),()) z)) = processLaw (newTimes τ d) (posteriorJumps τ B ρ y₀ d) (ν.withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)) :=
    process_congr _ (jumpLaws_eq τ B ρ y₀ hB hρ d) (intensity_eq hν h₀ d)
  rw [hazardPosterior,Kernel.lintegral_map _ measurable_snd _ hf',Kernel.comap_apply]
  refine h₂.trans ?_
  have h₄ (θ : Unit) : ∫⁻ N, f N ∂processLaw (newTimes τ d) (jumpLaws noCovariates τ B ρ y₀ d (θ,())) (ν.withDensity fun z => ENNReal.ofReal (survivalWeight noCovariates d (θ,()) z)) = ∫⁻ N, f N ∂processLaw (newTimes τ d) (posteriorJumps τ B ρ y₀ d) (ν.withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)) :=
    congrArg (fun M => ∫⁻ N, f N ∂M) h₃
  simp only [h₄,lintegral_const,measure_univ,mul_one]

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {ρ : Kernel ℝ ℝ} [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] {τ : J → ℝ} (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)]

omit [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] in
/-- For sizes s in the unit interval, the survival function is the product of 1-s over the points up to a time (see `HazardMarks.expNeg_logSize`), almost surely under the prior. -/
theorem ae_measure_lifetime_Ioi_eq_expNeg (hτ : Function.Injective τ) (hl : LocallyFinite τ)
    (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤) (t : ℝ) :
    ∀ᵐ N ∂processLaw τ B (α ⊗ₘ ρ), lifetime N (Ioi (t : EReal)) = expNeg (through logJump N t) := by
  have h₁ :=
      isModel (e := fun (_ : Fin 1) (_ : Unit) => (1 : ℝ≥0)) measurable_logJump (α ⊗ₘ ρ)
        (fun _ => measurable_const) measure_compProd_eq_zero hτ hl hf (Measure.dirac ()) B
          (fun _ => t) 0 t le_rfl
  have m₁ : Measurable fun N : Measure (ℝ × ℝ) => expNeg (through logJump N t) := measurable_expNeg.comp (Measure.measurable_lintegral (measurable_logJump.indicator (measurableSet_upto t)))
  rw [← prior_map]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (lifetime.measurable_coe measurableSet_Ioi) m₁)).mpr (h₁.mono fun p hp => ?_)
  refine Eq.trans hp ?_
  simp only [scaled,ENNReal.coe_one,one_mul]

omit [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] in
/-- The size s of a point is the conditional failure probability at its time: the probability of a failure up to time t is the integral of the survival probability before time x times s over the points (x,s) with x ≤ t. (By `HazardMarks.chance_self`, `chance logJump (x,s)` is s for s in the unit interval.) -/
theorem ae_measure_lifetime_Iic_eq_failures (hτ : Function.Injective τ) (hl : LocallyFinite τ)
    (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤) (t : ℝ) :
    ∀ᵐ N ∂processLaw τ B (α ⊗ₘ ρ), lifetime N (Iic (t : EReal)) = failures logJump N t := by
  have m₁ : Measurable fun N : Measure (ℝ × ℝ) => expNeg (through logJump N t) := measurable_expNeg.comp (Measure.measurable_lintegral (measurable_logJump.indicator (measurableSet_upto t)))
  have m₂ : Measurable fun N : Measure (ℝ × ℝ) => failureTimes measurable_logJump ((1 : ℝ≥0),N) (Iic t)+expNeg (through logJump N t) := (((failureTimes measurable_logJump).measurable_coe measurableSet_Iic).comp measurable_prodMk_left).add m₁
  have e₁ : scaled 1 logJump = logJump := funext fun z => by simp only [scaled,ENNReal.coe_one,one_mul]
  have h₁ : ∀ᵐ N ∂processLaw τ B (α ⊗ₘ ρ), Tame logJump N ∧ failureTimes measurable_logJump ((1 : ℝ≥0),N) (Iic t)+expNeg (through logJump N t) = 1 := by
    have m₃ : MeasurableSet {N : Measure (ℝ × ℝ) | Tame logJump N ∧ failureTimes measurable_logJump ((1 : ℝ≥0),N) (Iic t)+expNeg (through logJump N t) = 1} := (measurableSet_tame measurable_logJump).inter (m₂ (measurableSet_singleton 1))
    refine (ae_map_iff (measurable_process τ).aemeasurable m₃).mpr ((Measure.ae_prod_iff_ae_ae (measurable_process τ m₃)).mpr (ae_of_all _ fun s => ?_))
    have m₄ : MeasurableSet {N : Measure (ℝ × ℝ) | Tame logJump (jumps τ s+N) ∧ failureTimes measurable_logJump ((1 : ℝ≥0),jumps τ s+N) (Iic t)+expNeg (through logJump (jumps τ s+N) t) = 1} := measurable_prodMk_left (measurable_process τ m₃)
    refine (ae_map_iff PoissonProcess.measurable_sum.aemeasurable m₄).mpr ?_
    filter_upwards
      [ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable
        (ae_tame measurable_logJump (α ⊗ₘ ρ) hl hf s),ae_failures_add_expNeg_eq_one
          measurable_logJump (α ⊗ₘ ρ) measure_compProd_eq_zero hτ hl (hf t) s] with ω h₂ h₃
    refine ⟨h₂,?_⟩
    rw [measure_failureTimes_Iic_eq_failures measurable_logJump 1 h₂,e₁]
    exact h₃
  filter_upwards [h₁,ae_measure_lifetime_Ioi_eq_expNeg B hτ hl hf t] with N h₂ h₃
  have h₄ := h₂.2
  rw [measure_failureTimes_Iic_eq_failures measurable_logJump 1 h₂.1,e₁] at h₄
  exact CensoredLaws.upto_eq h₃ h₄

omit [Countable J] in
theorem prior_congr {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {π π' : Measure A} [SFinite π] [SFinite π'] {K : Kernel A X} [IsSFiniteKernel K] {Q : Kernel X A} [IsSFiniteKernel Q] (h : π = π') (h' : IsPosterior π K Q) : IsPosterior π' K Q := by
  subst h
  exact h'

/-- GV (2017), Theorem 13.15, second part, p. 409, with fixed jump times in the prior. -/
theorem hazard_posterior (hτ : Function.Injective τ) (hl : LocallyFinite τ) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤) (y₀ : ℝ)
    (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G] (hG : ∀ᵐ C ∂G, ∀ i, C i ≠ ⊥ ∧ (C i = ⊤ → ∀ᵐ N ∂processLaw τ B (α ⊗ₘ ρ), lifetime N {⊤} = 0)) :
    IsPosterior (processLaw τ B (α ⊗ₘ ρ)) (censored G) (hazardPosterior y₀ τ B (α ⊗ₘ ρ) ρ) := by
  refine posterior_random (fun _ : Fin n => lifetime) (fun C => ?_) G hG
  have hv (i : Fin n) : Measurable fun θ : Unit => noCovariates i (θ,()) := measurable_const
  have h₁ :=
      CountableJumps.isPosterior (a := sizes noCovariates logJump) hτ
        (measurable_sizes measurable_logJump measurable_noCovariates)
          (HazardModel.survival measurable_logJump hv) C B hl (Measure.dirac ()) () y₀ ()
            (ae_of_all _ fun θ i t => lintegral_indicator_ne_top (α ⊗ₘ ρ) hf (noCovariates i (θ,()))
              t) (isModel measurable_logJump (α ⊗ₘ ρ) hv measure_compProd_eq_zero hτ hl hf
                (Measure.dirac ()) B C)
  have h₂ := PosteriorTransfer.map h₁ (φ := Prod.snd) measurable_snd (experiment (fun _ : Fin n => lifetime) C) (ae_of_all _ fun p => by
    rw [experiment_apply,experiment_apply]
    rfl)
  have h₃ : (CountableJumps.prior (Measure.dirac ()) τ B (α ⊗ₘ ρ)).map Prod.snd = processLaw τ B (α ⊗ₘ ρ) := prior_map τ B (α ⊗ₘ ρ)
  exact prior_congr h₃ h₂

/-- GV (2017), Theorem 13.15, second part, p. 409: a version of the posterior is, for every data set, the law of an independent increment process. The intensity is multiplied by (1-s)^Y(x), and the jumps at the fixed times and at the failure times have the updated laws. If the norming constant of a jump law is zero or infinite, then this law is the point mass at y₀. The censoring times have any fixed joint law. -/
theorem exists_hazard_conjugacy (hτ : Function.Injective τ) (hl : LocallyFinite τ)
    (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1) (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (y₀ : ℝ)
    (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G] (hG : ∀ᵐ C ∂G, ∀ i, C i ≠ ⊥ ∧ (C i = ⊤ → ∀ᵐ N ∂processLaw τ B (α ⊗ₘ ρ), lifetime N {⊤} = 0)) :
    ∃ (Q : Kernel (Fin n → ℝ × Bool) (Measure (ℝ × ℝ))) (_ : IsMarkovKernel Q), IsPosterior (processLaw τ B (α ⊗ₘ ρ)) (censored G) Q ∧
      ∀ d, Q d = processLaw (newTimes τ d) (posteriorJumps τ B ρ y₀ d) ((α ⊗ₘ ρ).withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)) := by
  have hν : ∀ᵐ z ∂(α ⊗ₘ ρ), z.2 ∈ Icc (0 : ℝ) 1 := (Measure.ae_compProd_iff (measurable_snd measurableSet_Icc)).mpr (ae_of_all _ hρ)
  exact ⟨hazardPosterior y₀ τ B (α ⊗ₘ ρ) ρ,inferInstance,hazard_posterior B hτ hl hf y₀ G hG,
      fun d => hazardPosterior_apply y₀ τ B (α ⊗ₘ ρ) ρ hB hρ hν measure_compProd_eq_zero hf d⟩

end NonparametricBayes.HazardProcess
