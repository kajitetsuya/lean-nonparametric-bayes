/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.IIDUpdate
public import NonparametricBayes.Dirichlet.NextDraw

/-! # Finite sample Dirichlet process posterior
GV (2017), Theorem 4.6, p. 62. A sampler is constructed recursively for
every sample size on an arbitrary measurable space. An arbitrary supplied
posterior agrees almost everywhere under the countability hypothesis.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Draw n observations from the parameter. -/
def sampleIID (X : Type*) [MeasurableSpace X] (n : ℕ) :
    Kernel (ProbabilityMeasure X) (Fin n → X) :=
  finiteExperiment (fun _ => sampleOnce X)

instance (n : ℕ) : IsMarkovKernel (sampleIID X n) := by unfold sampleIID; infer_instance

theorem sampleIID_apply (n : ℕ) (p : ProbabilityMeasure X) :
    sampleIID X n p = Measure.pi (fun _ : Fin n => (p : Measure X)) := rfl

/-- A posterior version with the desired law at every ordered data vector,
including predictive-null samples and ties. No assumption of the existence
of a Dirichlet process at any other base is made. -/
theorem IsDirichletProcess.posterior_iid (h : IsDirichletProcess α D) (n : ℕ) :
    ∃ (R : Kernel (Fin n → X) (ProbabilityMeasure X)) (_hR : IsMarkovKernel R),
      IsPosterior D (sampleIID X n) R ∧
      ∀ y, IsDirichletProcess (α + ∑ i, Measure.dirac (y i)) (R y) := by
  induction n with
  | zero =>
    refine ⟨Kernel.const _ D, inferInstance, isPosterior_subsingleton _, fun y => ?_⟩
    simpa using h
  | succ n ih =>
    obtain ⟨R,hR,hP,hD⟩ := ih
    let a := (α univ + n).toNNReal
    let S := nextDraw R a 1
    have ht (y : Fin n → X) : ((α + ∑ i, Measure.dirac (y i)) univ).toNNReal = a := by
      simp [a]
    have hS : IsPosterior D (sampleIID X n ×ₖ sampleOnce X) S := by
      apply hP.sequential
      apply Filter.Eventually.of_forall
      intro y
      have hh := nextDraw_isPosterior R (hD y)
      rw [ht y] at hh
      exact hh
    let e := prependEquiv X n
    have he (p : ProbabilityMeasure X) :
        sampleIID X (n+1) p = ((sampleIID X n ×ₖ sampleOnce X) p).map e :=
      finiteExperiment_eq_map_prependEquiv (fun _ => sampleOnce X) p
    refine ⟨S.comap e.symm e.symm.measurable, inferInstance, hS.reindex e he, fun y => ?_⟩
    let z := fun i : Fin n => y i.succ
    have hh := (hD z).add_observation (y 0)
    rw [ht z] at hh
    have hb : α + ∑ i, Measure.dirac (y i) =
        (α + ∑ i, Measure.dirac (z i)) + Measure.dirac (y 0) := by
      rw [Fin.sum_univ_succ]
      unfold z
      ac_rfl
    have hr : S.comap e.symm e.symm.measurable y = reinforceKernel (R z) a 1 (y 0) := by
      rw [Kernel.comap_apply, show e.symm y = (z,y 0) from prependEquiv_symm y]
      exact nextDraw_apply R _ _ _ _
    exact ⟨by rw [hb]; exact hh.1, fun I _ _ _ f hf => by
      rw [hr, hb]; exact hh.2 I f hf⟩

/-- One predictive-null set suffices simultaneously for all partitions,
for any chosen posterior version. -/
theorem IsDirichletProcess.posterior_iid_ae (h : IsDirichletProcess α D) {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated (Fin n → X) (ProbabilityMeasure X)]
    {Q : Kernel (Fin n → X) (ProbabilityMeasure X)} [IsMarkovKernel Q]
    (hQ : IsPosterior D (sampleIID X n) Q) :
    ∀ᵐ y ∂(sampleIID X n ∘ₘ D), IsDirichletProcess (α + ∑ i, Measure.dirac (y i)) (Q y) := by
  obtain ⟨R,_,hR,hD⟩ := h.posterior_iid n
  filter_upwards [hQ.ae_eq hR Measure.AbsolutelyContinuous.rfl] with y he
  exact ⟨(hD y).1, fun I _ _ _ f hf =>
    (congrArg (Measure.map (partitionVector f)) (show Q y = R y from he)).trans
      ((hD y).2 I f hf)⟩

end NonparametricBayes
