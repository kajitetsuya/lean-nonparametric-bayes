/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LinearRadius
public import NonparametricBayesExamples.Bernoulli

/-! # A single fixed truth refutes every linear higher-moment radius
GV (2017), (8.8), p. 199. The truth is uniform on the unit interval.
It is held fixed as both the radius and the alternative vary.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

noncomputable def unitTruth : ProbabilityMeasure ℝ := ⟨uniformPrior, ⟨by
  rw [uniformPrior,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num⟩⟩

theorem uniform_radius_obstruction {k c : ℝ} (hk : 2 < k) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q : ProbabilityMeasure ℝ,
      (unitTruth : Measure ℝ) ≪ (Q : Measure ℝ) ∧ (Q : Measure ℝ) ≪ (unitTruth : Measure ℝ) ∧
      (∀ᵐ x ∂(Q : Measure ℝ), (unitTruth : Measure ℝ).rnDeriv (Q : Measure ℝ) x ≤ 2) ∧
      hellingerSq (unitTruth : Measure ℝ) (Q : Measure ℝ) < ENNReal.ofReal ((c*ε)^2) ∧
      kl (unitTruth : Measure ℝ) (Q : Measure ℝ) < ENNReal.ofReal (ε^2) ∧
      ¬ InLogRegion (unitTruth : Measure ℝ) (Q : Measure ℝ) k (ENNReal.ofReal (ε^2))
        (ENNReal.ofReal (ε^k)) := by
  refine priorBall_linear_radius_counterexample (unitTruth : Measure ℝ) ?_ hk hc
  intro t ht
  refine ⟨Icc 0 t,measurableSet_Icc,?_⟩
  change uniformPrior.real (Icc 0 t) = t
  rw [Measure.real, uniformPrior, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl ht.2.le), Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal ht.1.le]

end NonparametricBayes.Examples
