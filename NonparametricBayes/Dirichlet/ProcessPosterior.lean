/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import NonparametricBayes.Posterior.JointPartitions

/-! # One-observation Dirichlet process conjugacy
GV (2017), Theorem 4.6, p. 62. The kernel may have arbitrary values on
a predictive-null event. The proof does not condition on singletons.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    {R : Kernel X (ProbabilityMeasure X)} [IsMarkovKernel R]

/-- A measurable family with the updated process laws almost everywhere
is a reverse disintegration. No common dominating measure or topology is needed. -/
theorem IsDirichletProcess.isPosterior (h : IsDirichletProcess α D)
    (hR : ∀ᵐ x ∂(sampleOnce X ∘ₘ D), IsDirichletProcess (α + Measure.dirac x) (R x)) :
    IsPosterior D (sampleOnce X) R := by
  classical
  apply jointLaw_ext_cells
  intro I _ _ _ f hf i B hB
  have hu := hf (measurableSet_singleton i)
  have hv := measurable_partitionVector hf hB
  rw [Measure.compProd_apply_prod hu hv, Measure.map_apply measurable_swap (hu.prod hv),
    preimage_swap_prod, Measure.compProd_apply_prod hv hu]
  let L := dirichletLaw (Function.update (partitionShape f α) i (partitionShape f α i + 1))
  have he : (∫⁻ x in f ⁻¹' {i}, R x (partitionVector f ⁻¹' B) ∂(sampleOnce X ∘ₘ D)) =
      ∫⁻ _ in f ⁻¹' {i}, L B ∂(sampleOnce X ∘ₘ D) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hR, ae_restrict_mem hu] with x hx hi
    rw [← Measure.map_apply (measurable_partitionVector hf) hB, hx.2 I f hf,
      partitionShape_add_dirac hf (show f x = i from hi)]
  rw [he, setLIntegral_const]
  exact (h.cell_joint_eq hf i hB).symm

/-- Every version agrees almost surely with a supplied updated family.
Countability is used only to obtain a simultaneous equality of laws. -/
theorem IsDirichletProcess.posterior_ae
    [MeasurableSpace.CountableOrCountablyGenerated X (ProbabilityMeasure X)]
    (h : IsDirichletProcess α D)
    (hR : ∀ᵐ x ∂(sampleOnce X ∘ₘ D), IsDirichletProcess (α + Measure.dirac x) (R x))
    {Q : Kernel X (ProbabilityMeasure X)} [IsMarkovKernel Q]
    (hQ : IsPosterior D (sampleOnce X) Q) :
    ∀ᵐ x ∂(sampleOnce X ∘ₘ D), IsDirichletProcess (α + Measure.dirac x) (Q x) := by
  filter_upwards [hQ.ae_eq (h.isPosterior hR) Measure.AbsolutelyContinuous.rfl, hR] with x he hx
  have he' : Q x = R x := he
  exact ⟨hx.1, fun I _ _ _ f hf => (congrArg (Measure.map (partitionVector f)) he').trans
    (hx.2 I f hf)⟩

end NonparametricBayes
