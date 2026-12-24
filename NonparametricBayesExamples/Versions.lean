/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes

/-! A two-point experiment exposing the role of the sampling law in GV §1.3, p. 6. -/
@[expose] public section
open MeasureTheory ProbabilityTheory NonparametricBayes

namespace NonparametricBayes.Examples

/-- With a point prior and noiseless observation, two reverse disintegrations can
disagree almost surely under the data law of the other parameter. -/
theorem two_versions :
    ∃ Q R : Kernel Bool Bool, ∃ (_hQ : IsMarkovKernel Q) (_hR : IsMarkovKernel R),
      IsPosterior (Measure.dirac false) Kernel.id Q ∧
      IsPosterior (Measure.dirac false) Kernel.id R ∧
      ∀ᵐ x ∂Measure.dirac true, Q x ≠ R x := by
  let π := Measure.dirac false
  let R : Kernel Bool Bool := Kernel.const Bool π
  have hQ : IsPosterior π Kernel.id Kernel.id := by
    unfold IsPosterior
    rw [← compProd_posterior_eq_map_swap, Measure.id_comp]
    exact Measure.compProd_congr (posterior_id π).symm
  have he : R =ᵐ[π] (Kernel.id : Kernel Bool Bool) := by
    simp [π, Filter.EventuallyEq, R, Kernel.id_apply]
  have hR : IsPosterior π Kernel.id R := by
    unfold IsPosterior at hQ ⊢
    rw [Measure.id_comp] at hQ ⊢
    exact (Measure.compProd_congr he).trans hQ
  refine ⟨Kernel.id, R, inferInstance, inferInstance, hQ, hR, ?_⟩
  rw [ae_dirac_iff (Set.to_countable _).measurableSet]
  intro h
  have hh := congrArg (fun m : Measure Bool => m {true}) h
  simp [Kernel.id_apply, R, π] at hh

end NonparametricBayes.Examples
