/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Posterior
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Doob's posterior convergence theorem

GV (2017), Theorem 6.9, pp. 129–130. Exceptional sets for means are allowed
to depend on the integrable functional. Countably many events are handled
on a common set. The observation need not be a vector of independent variables.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω Θ : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Θ]
  [StandardBorelSpace Θ] [Nonempty Θ] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : ℕ → Type*} [mx : ∀ n, MeasurableSpace (X n)]

/-- Almost sure convergence of the posterior mean of a recoverable functional.
Only that functional must be measurable in the completion of the limiting
information. Equality of sigma algebras specifies what each observation reveals. -/
theorem ae_tendsto_posterior_mean {T : Ω → Θ} (hT : Measurable T)
    {Y : ∀ n, Ω → X n} (hy : ∀ n, Measurable (Y n)) (F : Filtration ℕ m)
    (hF : ∀ n, (mx n).comap (Y n) = F n)
    {f : Θ → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (T ω)) μ)
    (hrec : AEStronglyMeasurable[⨆ n, F n] (fun ω => f (T ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ θ, f θ ∂condDistrib T (Y n) μ (Y n ω))
      atTop (𝓝 (f (T ω))) := by
  let g := hrec.mk (fun ω => f (T ω))
  have he : (fun ω => f (T ω)) =ᵐ[μ] g := hrec.ae_eq_mk
  have hg : Integrable g μ := hi.congr he
  have hl := hg.tendsto_ae_condExp (ℱ := F) hrec.stronglyMeasurable_mk
  have hall : ∀ᵐ ω ∂μ, ∀ n, (μ[g | F n]) ω =
      ∫ θ, f θ ∂condDistrib T (Y n) μ (Y n ω) := by
    refine ae_all_iff.mpr fun n => ?_
    have h := condExp_ae_eq_integral_condDistrib (hy n) hT.aemeasurable hf.stronglyMeasurable hi
    rw [hF n] at h
    exact (condExp_congr_ae he.symm).trans h
  filter_upwards [hl, hall, he] with ω hw hω hval
  rw [show f (T ω) = g ω from hval]
  exact hw.congr' (.of_forall hω)

/-- Frequentist form of Doob's mean assertion. The data live on an arbitrary
full-sample space Z given the parameter, and the prior is fixed. -/
theorem ae_tendsto_doob_mean {Z : Type*} [MeasurableSpace Z] (π : Measure Θ) [IsFiniteMeasure π]
    (K : Kernel Θ Z) [IsMarkovKernel K]
    {Y : ∀ n, Z → X n} (hy : ∀ n, Measurable (Y n))
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Θ × Z)))
    (hF : ∀ n, (mx n).comap (fun p : Θ × Z => Y n p.2) = F n)
    {f : Θ → ℝ} (hf : Measurable f) (hi : Integrable f π)
    (hrec : AEStronglyMeasurable[⨆ n, F n] (fun p : Θ × Z => f p.1) (π ⊗ₘ K)) :
    ∀ᵐ θ ∂π, ∀ᵐ z ∂K θ,
      Tendsto (fun n => ∫ t, f t ∂condDistrib Prod.fst
        (fun p : Θ × Z => Y n p.2) (π ⊗ₘ K) (Y n z)) atTop (𝓝 (f θ)) := by
  have hi' : Integrable f ((π ⊗ₘ K).map Prod.fst) := by
    change Integrable f (π ⊗ₘ K).fst
    rw [Measure.fst_compProd]
    exact hi
  exact Measure.ae_ae_of_ae_compProd (ae_tendsto_posterior_mean measurable_fst
    (fun n => (hy n).comp measurable_snd) F hF hf
    (hi'.comp_measurable measurable_fst) hrec)

/-- On a countable measurable determining class, all posterior probabilities
converge on one common event. GV p. 129 uses this countable intersection. -/
theorem ae_tendsto_doob_events {Z I : Type*} [MeasurableSpace Z] [Countable I]
    (π : Measure Θ) [IsFiniteMeasure π] (K : Kernel Θ Z) [IsMarkovKernel K]
    {Y : ∀ n, Z → X n} (hy : ∀ n, Measurable (Y n))
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Θ × Z)))
    (hF : ∀ n, (mx n).comap (fun p : Θ × Z => Y n p.2) = F n)
    (U : I → Set Θ) (hu : ∀ i, MeasurableSet (U i))
    (hrec : ∀ i, AEStronglyMeasurable[⨆ n, F n]
      (fun p : Θ × Z => (U i).indicator (1 : Θ → ℝ) p.1) (π ⊗ₘ K)) :
    ∀ᵐ θ ∂π, ∀ᵐ z ∂K θ, ∀ i,
      Tendsto (fun n => (condDistrib Prod.fst (fun p : Θ × Z => Y n p.2)
        (π ⊗ₘ K) (Y n z)).real (U i)) atTop (𝓝 ((U i).indicator (1 : Θ → ℝ) θ)) := by
  have hall := fun i => ae_tendsto_doob_mean π K hy F hF (f := (U i).indicator (1 : Θ → ℝ))
    (measurable_const.indicator (hu i)) ((integrable_const (1:ℝ)).indicator (hu i)) (hrec i)
  filter_upwards [ae_all_iff.mpr hall] with θ hθ
  filter_upwards [ae_all_iff.mpr hθ] with z hz
  intro i
  simpa only [integral_indicator_one (hu i)] using hz i

end NonparametricBayes
