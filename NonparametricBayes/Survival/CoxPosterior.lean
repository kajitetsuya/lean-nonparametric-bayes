/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardModel
public import NonparametricBayes.Survival.RandomCensoring

/-! # The posterior in the proportional hazards model with random right censoring
GV (2017), Theorem 13.15, p. 409, and Theorem 13.32, p. 424. Given a parameter θ and a random measure N, survival time i has the survival function exp(-e_i A(t)), where A(t) is the sum of the jump sizes b(x,y) of the points of N with x ≤ t, and where e_i is a function of θ and of the covariates. The covariates and the censoring times have any joint law, are independent of the parameter and N, and are conditionally independent of the survival times. The covariates are observed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CoxPosterior
open HazardSums CensoredLaws SurvivalPosterior HazardKernel KnownJumps CountableJumps HazardModel PosteriorTransfer RandomCensoring

variable {J Θ V Y : Type*} [Countable J] [MeasurableSpace Θ] [MeasurableSpace V] [MeasurableSpace Y] {n : ℕ} {b : ℝ × Y → ℝ≥0∞} (hb : Measurable b) {e : Fin n → Θ × V → ℝ≥0} (he : ∀ i, Measurable (e i))

/-- The jump sizes for observation i. -/
def sizes (e : Fin n → Θ × V → ℝ≥0) (b : ℝ × Y → ℝ≥0∞) (i : Fin n) (q : (Θ × V) × (ℝ × Y)) : ℝ≥0∞ := e i q.1*b q.2

include hb he in
omit [Countable J] in
theorem measurable_sizes (i : Fin n) : Measurable (sizes e b i) := ((he i).comp measurable_fst).coe_nnreal_ennreal.mul (hb.comp measurable_snd)

/-- The law of survival time i, given the covariates, the parameter, and the random measure. -/
def times (i : Fin n) : Kernel (V × (Θ × Measure (ℝ × Y))) EReal := (survival hb he i).comap (fun p => ((p.2.1,p.1),p.2.2)) ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)

instance (i : Fin n) : IsMarkovKernel (times hb he i) := by unfold times; infer_instance

/-- The law of the censored observations, given the covariates, the censoring times, the parameter, and the random measure. -/
def outcomes : Kernel ((V × (Fin n → EReal)) × (Θ × Measure (ℝ × Y))) (Fin n → ℝ × Bool) := (recorded (times hb he)).comap (fun q => (q.1.2,(q.1.1,q.2))) (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))

instance : IsMarkovKernel (outcomes hb he) := by unfold outcomes; infer_instance

/-- The law of the covariates and the censored observations, given the parameter and the random measure. The covariates and the censoring times have the joint law G. -/
def data (G : Measure (V × (Fin n → EReal))) [IsProbabilityMeasure G] : Kernel (Θ × Measure (ℝ × Y)) (V × (Fin n → ℝ × Bool)) := averaged G (observed measurable_fst (outcomes hb he))

instance (G : Measure (V × (Fin n → EReal))) [IsProbabilityMeasure G] : IsMarkovKernel (data hb he G) := by unfold data; infer_instance

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {ρ : Kernel ℝ Y} [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]
  {τ : J → ℝ} (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]

theorem experiment_congr {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {π : Measure A} [SFinite π] {K K' : Kernel A X} [IsSFiniteKernel K] [IsSFiniteKernel K'] {Q : Kernel X A} [IsSFiniteKernel Q] (h : K = K') (h' : IsPosterior π K' Q) : IsPosterior π K Q := by
  subst h
  exact h'

omit [Countable J] in
/-- For given covariates and censoring times, the observations are independent. -/
theorem outcomes_eq (w : V × (Fin n → EReal)) (hv : ∀ i, Measurable fun θ => e i (θ,w.1)) : (outcomes hb he).comap (fun p => (w,p)) measurable_prodMk_left = (recorded (survival hb hv)).comap (fun p => (w.2,p)) measurable_prodMk_left := by
  ext1 p
  rw [Kernel.comap_apply,Kernel.comap_apply,outcomes,Kernel.comap_apply,recorded_apply,recorded_apply]
  rfl

/-- The posterior law of the parameter and the random measure in the proportional hazards model. -/
theorem isPosterior (hτ : Function.Injective τ) (hl : LocallyFinite τ) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z ∂(α ⊗ₘ ρ) ≠ ⊤) (Pi : Measure Θ) [IsProbabilityMeasure Pi] (θ₀ : Θ) (y₀ : Y)
    (G : Measure (V × (Fin n → EReal))) [IsProbabilityMeasure G]
    (hG : ∀ᵐ w ∂G, ∀ i, w.2 i ≠ ⊥ ∧ (w.2 i = ⊤ → ∀ᵐ p ∂CountableJumps.prior Pi τ B (α ⊗ₘ ρ), times hb he i (w.1,p) {⊤} = 0)) :
    IsPosterior (CountableJumps.prior Pi τ B (α ⊗ₘ ρ)) (data hb he G) (posterior Pi θ₀ y₀ τ B (α ⊗ₘ ρ) ρ (measurable_sizes hb he)) := by
  refine isPosterior_average_observed measurable_fst G (outcomes hb he) (hG.mono fun w hw => ?_)
  have hv (i : Fin n) : Measurable fun θ => e i (θ,w.1) := (he i).comp measurable_prodMk_right
  have h₁ (C : Fin n → ℝ) :=
      CountableJumps.isPosterior (a := sizes e b) hτ (measurable_sizes hb he) (survival hb hv) C B
        hl Pi θ₀ y₀ w.1
          (ae_of_all _ fun θ i t => lintegral_indicator_ne_top (α ⊗ₘ ρ) hf (e i (θ,w.1)) t)
            (isModel hb (α ⊗ₘ ρ) hv measure_compProd_eq_zero hτ hl hf Pi B C)
  have h₂ := posterior_fixed (survival hb hv) h₁ (C := w.2) hw
  have h₃ := outcomes_eq hb he w hv
  exact experiment_congr h₃ h₂

end NonparametricBayes.CoxPosterior
