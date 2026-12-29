/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedDensityRate
public import NonparametricBayes.Posterior.DominatedBayes
public import NonparametricBayes.Mixture.SigmaProduct

/-! # Constructing tree priors on a coded space
Castillo (2017), pp. 2075–2078. The inverse need only work
on the image of the coding. A full-measure image under the
uniform path law suffices for all dominated tree draws.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : ℕ → ℝ≥0} {code : X → ℕ → Bool}

theorem exists_coded_prior_eq (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hc : MeasurableEmbedding code) (hμ : μ.map code = uniformPaths Bool) :
    ∃ π : ProbabilityMeasure (ProbabilityMeasure X), (π : Measure _).map (lawCode code) =
      binaryLawPrior a := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨d,hd,he⟩ := hc.exists_measurable_extend measurable_id (fun _ => hX)
  let f := fun q : ProbabilityMeasure (ℕ → Bool) => q.map d
  have hf : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
      (fun q : ProbabilityMeasure (ℕ → Bool) => (q : Measure (ℕ → Bool)).map d) ?_)
    intro s h
    simp_rw [Measure.map_apply hd h]
    exact (sampleOnce _).measurable_coe (hd h)
  have hi := isProbabilityMeasure_binaryLawPrior a
  have hp : IsProbabilityMeasure ((binaryLawPrior a).map f) :=
    ⟨by rw [Measure.map_apply hf .univ,preimage_univ,measure_univ]⟩
  have hset : MeasurableSet {q : ProbabilityMeasure (ℕ → Bool) |
      (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool} :=
    (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
  have hq : ∀ᵐ q : ProbabilityMeasure (ℕ → Bool) ∂binaryLawPrior a,
      (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool :=
    (ae_map_iff measurable_treeLawMap.aemeasurable hset).mpr
      (ae_absolutelyContinuous_symmetricTree Bool ha hs)
  have hr : ∀ᵐ y ∂uniformPaths Bool, y ∈ range code := by
    rw [← hμ]
    exact (ae_map_iff (p := fun y => y ∈ range code) hc.measurable.aemeasurable
      hc.measurableSet_range).mpr (ae_of_all _ fun _ => mem_range_self _)
  refine ⟨⟨_,hp⟩,?_⟩
  change ((binaryLawPrior a).map f).map (lawCode code) = _
  rw [Measure.map_map (measurable_lawCode hc.measurable) hf]
  refine (Measure.map_congr ?_).trans (Measure.map_id)
  filter_upwards [hq] with q hq'
  apply Subtype.ext
  change ((q : Measure (ℕ → Bool)).map d).map code = q
  rw [Measure.map_map hc.measurable hd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hq'.ae_le hr] with y hy
  obtain ⟨x,rfl⟩ := hy
  exact congrArg code (congrFun he x)

theorem exists_coded_posterior
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hc : MeasurableEmbedding code) (hμ : μ.map code = uniformPaths Bool)
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]
    (hπ : π.map (lawCode code) = binaryLawPrior a) (n : ℕ)
    [MeasurableSpace.CountablyGenerated (Fin n → X)] :
    ∃ R : Kernel (Fin n → X) (ProbabilityMeasure X),
      ∃ _ : IsMarkovKernel R, IsPosterior π (sampleIID X n) R := by
  let M := Measure.pi (fun _ : Fin n => μ)
  obtain ⟨w,hw,he⟩ := exists_joint_density (sampleIID X n) M
  have ht : ∀ᵐ q : ProbabilityMeasure X ∂π, (q : Measure X) ≪ μ :=
    ae_absolutelyContinuous_coded_tree ha hs hc.measurable hc.comap_eq.symm hμ hπ
  refine ⟨updateKernel π w hw (Kernel.const _ π),inferInstance,
    isPosterior_updateKernel (ν := M) hw ?_ _⟩
  filter_upwards [ht] with q hq
  exact he q (absolutelyContinuous_pi_sigma (fun _ : Fin n => hq))

end NonparametricBayes
