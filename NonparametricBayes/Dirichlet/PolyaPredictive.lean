/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.SamplePosterior

/-! # Predictive distribution after a finite sample
Consequence of GV (2017), Theorem 4.6, p. 62. This formula applies to
the next observation on any measurable space and includes ties.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- The predictive probability of a set averages its base mass and sample
count with the total augmented mass as denominator. -/
theorem IsDirichletProcess.polya (h : IsDirichletProcess α D) (n : ℕ) :
    ∃ (R : Kernel (Fin n → X) (ProbabilityMeasure X)) (_hR : IsMarkovKernel R),
      IsPosterior D (sampleIID X n) R ∧
      ∀ y s, MeasurableSet s → (sampleOnce X ∘ₖ R) y s =
        (α s + ∑ i, Measure.dirac (y i) s) / (α univ + n) := by
  obtain ⟨R,hR,hP,hD⟩ := h.posterior_iid n
  refine ⟨R,hR,hP,fun y s hs => ?_⟩
  change (sampleOnce X ∘ₘ R y) s = _
  rw [(hD y).measure_bind_sampleOnce_eq hs]
  simp

/-- A marginal statement for the actual product experiment. The first
n observations are the tail of a vector of length n+1 and the fresh
observation is coordinate zero. -/
theorem IsDirichletProcess.exists_bind_prod_sampleIID_eq_compProd_bind (h : IsDirichletProcess α D)
    (n : ℕ) :
    ∃ (K : Kernel (Fin n → X) X) (_hK : IsMarkovKernel K),
      (sampleIID X n ×ₖ sampleOnce X) ∘ₘ D = (sampleIID X n ∘ₘ D) ⊗ₘ K ∧
      ∀ y s, MeasurableSet s → K y s =
        (α s + ∑ i, Measure.dirac (y i) s) / (α univ + n) := by
  obtain ⟨R,_,hP,hK⟩ := h.polya n
  exact ⟨sampleOnce X ∘ₖ R, inferInstance, hP.bind_prod_eq_compProd_bind (sampleOnce X), hK⟩

end NonparametricBayes
