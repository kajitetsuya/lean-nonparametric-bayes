/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.PolyaPredictive

/-! # Conjugacy for observations with arbitrary finite labels
GV (2017), Theorem 4.6, p. 62. The enumeration is used only in the proof.
Posterior laws depend on the counting measure, even on nonstandard spaces.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- A posterior at every sample indexed by an arbitrary finite type. -/
theorem IsDirichletProcess.posterior_finite (h : IsDirichletProcess α D)
    (I : Type*) [Fintype I] :
    ∃ (R : Kernel (I → X) (ProbabilityMeasure X)) (_hR : IsMarkovKernel R),
      IsPosterior D (finiteExperiment (fun _ : I => sampleOnce X)) R ∧
      ∀ y, IsDirichletProcess (α + ∑ i, Measure.dirac (y i)) (R y) := by
  let e := (Fintype.equivFin I).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => X) e
  obtain ⟨R,hR,hP,hD⟩ := h.posterior_iid (Fintype.card I)
  have he (p : ProbabilityMeasure X) :
      finiteExperiment (fun _ : I => sampleOnce X) p =
        (sampleIID X (Fintype.card I) p).map E :=
    (measurePreserving_piCongrLeft (α := fun _ : I => X)
      (fun _ => (p : Measure X)) e).map_eq.symm
  refine ⟨R.comap E.symm E.symm.measurable, inferInstance, hP.reindex E he, fun y => ?_⟩
  have hx : ∑ j, Measure.dirac (E.symm y j) = ∑ i, Measure.dirac (y i) := by
    exact (Finset.sum_congr rfl (fun j _ =>
      congrArg Measure.dirac (Equiv.piCongrLeft_symm_apply (fun _ => X) e y j))).trans
        (e.sum_comp (fun i => Measure.dirac (y i)))
  have hd := hD (E.symm y)
  exact ⟨by rw [← hx]; exact hd.1, fun J _ _ _ f hf => by
    rw [← hx]; exact hd.2 J f hf⟩

/-- Two data sets with equal counting measures give the same updated law
for any choices satisfying the all-data partition statement. -/
theorem dirichlet_update_eq_of_counts {I J : Type*} [Fintype I] [Fintype J]
    {x : I → X} {y : J → X}
    {P Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hx : IsDirichletProcess (α + ∑ i, Measure.dirac (x i)) P)
    (hy : IsDirichletProcess (α + ∑ j, Measure.dirac (y j)) Q)
    (he : ∑ i, Measure.dirac (x i) = ∑ j, Measure.dirac (y j)) : P = Q := by
  apply hx.unique
  exact ⟨by rw [he]; exact hy.1, fun J _ _ _ f hf => by rw [he]; exact hy.2 J f hf⟩

end NonparametricBayes
