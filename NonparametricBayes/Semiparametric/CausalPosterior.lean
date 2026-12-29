/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalTheorem
public import NonparametricBayes.Semiparametric.MarkedPosterior
public import NonparametricBayes.Posterior.PartitionLaw

/-! # The posterior in the missing response model
Ray and van der Vaart, Annals of Statistics 48 (2020), (3.1), p. 8 of the PDF. The prior is the product of a prior on the two logits and a Dirichlet process prior on the covariate law. The prior on the logits is arbitrary, except that the logits are jointly measurable in the parameter and the covariate. The base measure of the Dirichlet process is not zero. The product measure in the Bernstein–von Mises theorem is then a version of the posterior. The factor for the covariate law is a Dirichlet process with the updated base measure at every sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes.CausalInference

open Marked

variable {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ] {ξ η : Θ → Z → ℝ} {n : ℕ}

/-- The conditional probability of a response in the two logits. -/
def logitMass (ξ η : Θ → Z → ℝ) (θ : Θ) (z : Z) (o : Response) : ℝ≥0∞ := ENNReal.ofReal (responseMass (sigmoid (ξ θ z)) (sigmoid (η θ z)) o)

theorem sigmoid_mem (y : ℝ) : sigmoid y ∈ Icc (0:ℝ) 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩

theorem measurable_logitMass (hξ : Measurable (Function.uncurry ξ)) (hη : Measurable (Function.uncurry η)) :
    Measurable fun w : Θ × Z × Response => logitMass ξ η w.1 w.2.1 w.2.2 := by
  have h : Measurable fun w : (Θ × Z) × Response => logitMass ξ η w.1.1 w.1.2 w.2 := by
    refine measurable_from_prod_countable_left fun o => ?_
    have h₁ : Measurable fun w : Θ × Z => sigmoid (ξ w.1 w.2) := continuous_sigmoid.measurable.comp hξ
    have h₂ : Measurable fun w : Θ × Z => sigmoid (η w.1 w.2) := continuous_sigmoid.measurable.comp hη
    refine Measurable.ennreal_ofReal ?_
    match o with
    | .missing => exact h₁.const_sub 1
    | .recorded true => exact h₁.mul h₂
    | .recorded false => exact h₁.mul (h₂.const_sub 1)
  exact h.comp (by fun_prop : Measurable fun w : Θ × Z × Response => ((w.1,w.2.1),w.2.2))

/-- Reweighting the counting measure gives the law of the response. -/
theorem lintegral_count_eq_lintegral_responseMeasure {e c : ℝ} (f : Response → ℝ≥0∞) :
    ∫⁻ o, ENNReal.ofReal (responseMass e c o)*f o ∂Measure.count = ∫⁻ o, f o ∂responseMeasure e c := by
  rw [lintegral_count,tsum_fintype,responseMeasure,lintegral_add_measure,lintegral_add_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  have h (g : Response → ℝ≥0∞) : ∑ o, g o = g .missing+g (.recorded true)+g (.recorded false) := by
    have h₁ : (Finset.univ : Finset Response) = {.missing,.recorded true,.recorded false} := by decide
    rw [h₁,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,add_assoc]
  exact h _

omit [MeasurableSpace Z] [MeasurableSpace Θ] in
theorem lintegral_logitMass (θ : Θ) (z : Z) : ∫⁻ o, logitMass ξ η θ z o ∂Measure.count = 1 := by
  have := isProbabilityMeasure_responseMeasure (sigmoid_mem (ξ θ z)) (sigmoid_mem (η θ z))
  have h :=
      lintegral_count_eq_lintegral_responseMeasure (e := sigmoid (ξ θ z)) (c := sigmoid (η θ z))
        fun _ => 1
  rw [lintegral_const,measure_univ] at h
  simp only [mul_one] at h
  exact h

/-- The law of an observation given the logits and the covariate law. -/
def observationKernel (hξ : Measurable (Function.uncurry ξ)) (hη : Measurable (Function.uncurry η)) :
    Kernel (Θ × ProbabilityMeasure Z) (Z × Response) := pairKernel Measure.count (measurable_logitMass hξ hη)

theorem isMarkovKernel_observationKernel (hξ : Measurable (Function.uncurry ξ))
    (hη : Measurable (Function.uncurry η)) :
    IsMarkovKernel (observationKernel hξ hη) := isMarkovKernel_pairKernel _ lintegral_logitMass

attribute [instance] isMarkovKernel_observationKernel

/-- The observation has the law `causalLaw` with the probabilities given by the logits. -/
theorem observationKernel_apply (hξ : Measurable (Function.uncurry ξ)) (hη : Measurable (Function.uncurry η)) (w : Θ × ProbabilityMeasure Z) :
    observationKernel hξ hη w = causalLaw (w.2 : Measure Z)
      (e := fun z => sigmoid (ξ w.1 z)) (c := fun z => sigmoid (η w.1 z)) (continuous_sigmoid.measurable.comp (hξ.comp measurable_prodMk_left))
        (continuous_sigmoid.measurable.comp (hη.comp measurable_prodMk_left)) := by
  have he : Measurable fun z => sigmoid (ξ w.1 z) := continuous_sigmoid.measurable.comp (hξ.comp measurable_prodMk_left)
  have hc : Measurable fun z => sigmoid (η w.1 z) := continuous_sigmoid.measurable.comp (hη.comp measurable_prodMk_left)
  change _ = causalLaw (w.2 : Measure Z) he hc
  have := isMarkovKernel_responseKernel (he := he) (hc := hc) (fun z => sigmoid_mem _) fun z =>
      sigmoid_mem _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [causalLaw,Measure.lintegral_compProd hf]
  refine (lintegral_pairMeasure (measurable_logitMass hξ hη) w hf).trans (lintegral_congr fun z => ?_)
  exact lintegral_count_eq_lintegral_responseMeasure fun o => f (z,o)

/-- A posterior for the product prior exists. It is the product of the update of the prior on the logits and a Dirichlet process posterior. -/
theorem exists_posterior {ρ : Measure Θ} [IsProbabilityMeasure ρ] {α : Measure Z} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure Z)}
    [IsProbabilityMeasure D] (hD : IsDirichletProcess α D) (hξ : Measurable (Function.uncurry ξ)) (hη : Measurable (Function.uncurry η)) (n : ℕ) :
    ∃ (S : Kernel (Fin n → Z) (ProbabilityMeasure Z)) (_ : IsMarkovKernel S) (R : Kernel (Fin n → Z × Response) (Θ × ProbabilityMeasure Z))
      (_ : IsMarkovKernel R), (∀ z, IsDirichletProcess (α+∑ i, Measure.dirac (z i)) (S z)) ∧
        (∀ x, R x = (logitPosterior ρ ξ η x).prod (S fun i => (x i).1)) ∧
          IsPosterior (ρ.prod D) (finiteExperiment fun _ : Fin n => observationKernel hξ hη) R := by
  obtain ⟨S,hS,hS₁,hS₂⟩ := hD.posterior_iid n
  have := isMarkovKernel_observationKernel hξ hη
  unfold observationKernel at this
  exact ⟨S,hS,pairPosterior ρ (measurable_logitMass hξ hη) S,inferInstance,hS₂,fun x => pairPosterior_apply _ S x,
    pair_posterior (measurable_logitMass hξ hη) hS₁⟩

/-- Formula (3.1). For every choice of the Dirichlet laws with the updated base measures, the product of the update of the prior on the logits and the Dirichlet law is a posterior for the product prior. -/
theorem exists_eq_prod_logitPosterior_and_isPosterior_prod {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    {α : Measure Z} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure Z)}
    [IsProbabilityMeasure D] (hD : IsDirichletProcess α D) (hξ : Measurable (Function.uncurry ξ)) (hη : Measurable (Function.uncurry η)) (n : ℕ)
    {Q : (Fin n → Z × Response) → Measure (ProbabilityMeasure Z)} [∀ x, IsProbabilityMeasure (Q x)]
    (hQ : ∀ x, IsDirichletProcess (α+∑ i, Measure.dirac (x i).1) (Q x)) :
    ∃ (R : Kernel (Fin n → Z × Response) (Θ × ProbabilityMeasure Z)) (_ : IsMarkovKernel R),
      (∀ x, R x = (logitPosterior ρ ξ η x).prod (Q x)) ∧ IsPosterior (ρ.prod D) (finiteExperiment fun _ : Fin n => observationKernel hξ hη) R := by
  obtain ⟨S,hS,R,hR,h₁,h₂,h₃⟩ := exists_posterior (ρ := ρ) hD hξ hη n
  exact ⟨R,hR,fun x => by rw [h₂ x,(h₁ _).unique (hQ x)],h₃⟩

end NonparametricBayes.CausalInference
