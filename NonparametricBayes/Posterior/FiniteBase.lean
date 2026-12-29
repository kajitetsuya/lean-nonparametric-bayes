/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.AtomicProcess

/-! # Dirichlet laws on a finite measurable space
Finite base-space case of GV (2017), Definition 4.1, p. 59.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem existsUnique_dirichlet_finite (β : Measure I) [IsFiniteMeasure β] (hb : β univ ≠ 0) :
    ∃! D : ProbabilityMeasure (ProbabilityMeasure I), IsDirichletProcess β (D : Measure _) := by
  let a := partitionShape id β
  have ha : ∃ i, 0 < a i := by
    by_contra! hz
    have he : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hz i) bot_le
    have ht : ((∑ i, a i : ℝ≥0) : ℝ≥0∞) = β univ := partitionShape_total_eq measurable_id β
    rw [he, ENNReal.coe_zero] at ht
    exact hb ht.symm
  apply existsUnique_dirichlet_atomic id a ha
  have he := Measure.sum_smul_dirac β
  rw [Measure.sum_fintype] at he
  simpa [atomicMass, a, partitionShape, measure_ne_top] using he.symm

end NonparametricBayes
