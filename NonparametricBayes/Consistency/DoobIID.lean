/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.DoobConsistency
public import NonparametricBayes.Series.CoordinateKernel
public import NonparametricBayes.PolyaTree.VisitError
public import NonparametricBayes.Contraction.LogLaw

/-! # Doob consistency for identifiable models with independent observations
GV (2017), Theorem 6.9, p. 129 and Proposition 6.10, p. 130. The proposition recovers an identifiable parameter from
independent observations, and the theorem gives consistency when the parameter can be recovered. This file combines the
two. The parameter space is standard Borel, as in the proposition. The sample space only needs a countably generated
σ-field, while the proposition has a standard Borel sample space. The model is a kernel, so the probability of each
measurable set is a measurable function of the parameter. Recovery holds for every parameter, and consistency holds for
almost every parameter under the prior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]

theorem exists_real_code (X : Type*) [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    ∃ φ : X → ℝ, Measurable φ ∧ ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ φ ⁻¹' t = s := by
  have he := measurableEmbedding_embeddingReal (ℕ → Bool)
  refine ⟨embeddingReal (ℕ → Bool) ∘ MeasurableSpace.mapNatBool X,
    he.measurable.comp (MeasurableSpace.measurable_mapNatBool X),fun s hs => ?_⟩
  have hcode : mX ≤ MeasurableSpace.comap (MeasurableSpace.mapNatBool X) inferInstance := by
    conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n,rfl⟩
    refine ⟨{b | b n = true},measurableSet_eq_fun (measurable_pi_apply n) measurable_const,?_⟩
    ext x
    simp [MeasurableSpace.mapNatBool]
  obtain ⟨u,hu,rfl⟩ := hcode s hs
  exact ⟨embeddingReal (ℕ → Bool) '' u,he.measurableSet_image.mpr hu,by
    rw [preimage_comp,he.injective.preimage_image]⟩

variable {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]

/-- The full sample given the parameter. -/
def pathKernel (κ : Kernel Θ X) [IsMarkovKernel κ] : Kernel Θ (ℕ → X) := independentKernel fun _ => κ

instance (κ : Kernel Θ X) [IsMarkovKernel κ] : IsMarkovKernel (pathKernel κ) := by
  unfold pathKernel; infer_instance

/-- For every parameter, an identifiable parameter is almost surely equal to a fixed measurable function of the infinite sample. GV (2017), Proposition 6.10, p. 130, here for a countably generated sample space. -/
theorem exists_recovery (κ : Kernel Θ X) [IsMarkovKernel κ] (hi : Function.Injective κ) :
    ∃ g : (ℕ → X) → Θ, Measurable g ∧ ∀ θ, ∀ᵐ x ∂pathKernel κ θ, g x = θ := by
  obtain ⟨φ,hφ,hc⟩ := exists_real_code X
  let U (q : ℚ) : Set X := φ ⁻¹' Iic (q:ℝ)
  have hU (q) : MeasurableSet (U q) := hφ measurableSet_Iic
  let J : Θ → ℚ → ℝ := fun θ q => (κ θ).real (U q)
  have hJ : Measurable J := measurable_pi_iff.mpr fun q => (κ.measurable_coe (hU q)).ennreal_toReal
  have hJi : Function.Injective J := by
    intro a b hab
    apply hi
    have hm : (κ a).map φ = (κ b).map φ := by
      have : IsProbabilityMeasure ((κ a).map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
      refine ext_of_generate_finite _ ((BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ (by
        rw [Measure.map_apply hφ .univ,Measure.map_apply hφ .univ]; simp)
      intro s hs
      simp only [mem_iUnion,mem_singleton_iff] at hs
      obtain ⟨q,rfl⟩ := hs
      rw [Measure.map_apply hφ measurableSet_Iic,Measure.map_apply hφ measurableSet_Iic]
      exact (measureReal_eq_measureReal_iff).mp (congrFun hab q)
    ext s hs
    obtain ⟨t,ht,rfl⟩ := hc s hs
    rw [← Measure.map_apply hφ ht,hm,Measure.map_apply hφ ht]
  have he : MeasurableEmbedding J := hJ.measurableEmbedding hJi
  let T : (ℕ → X) → ℚ → ℝ := fun x q => limsup (fun n : ℕ => (∑ i ∈ Finset.range n, (U q).indicator (1 : X → ℝ) (x i))/n) atTop
  have hT : Measurable T := by
    refine measurable_pi_iff.mpr fun q => Measurable.limsup fun n => ?_
    exact (Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hU q)).comp (measurable_pi_apply i)).div_const _
  refine ⟨he.invFun ∘ T,he.measurable_invFun.comp hT,fun θ => ?_⟩
  have h (q : ℚ) := ae_tendsto_sample_average (P := κ θ) (f := (U q).indicator (1 : X → ℝ))
    (measurable_const.indicator (hU q)) ((integrable_const (1:ℝ)).indicator (hU q))
  filter_upwards [ae_all_iff.mpr h] with x hx
  have ht : T x = J θ := by
    funext q
    refine (hx q).limsup_eq.trans ?_
    exact integral_indicator_one (hU q)
  rw [Function.comp_apply,ht,he.leftInverse_invFun θ]

/-- The information in the first n observations. -/
def pathInformation (Θ X : Type*) [MeasurableSpace Θ] [mX : MeasurableSpace X] : Filtration ℕ (inferInstance : MeasurableSpace (Θ × (ℕ → X))) where
  seq n := MeasurableSpace.comap (fun p : Θ × (ℕ → X) => prefixSample n p.2) inferInstance
  mono' m n h := by
    have : (fun p : Θ × (ℕ → X) => prefixSample m p.2) =
      (fun y : Fin n → X => fun i : Fin m => y (Fin.castLE h i)) ∘ fun p => prefixSample n p.2 := rfl
    change MeasurableSpace.comap (fun p : Θ × (ℕ → X) => prefixSample m p.2) _ ≤ _
    rw [this,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (by fun_prop))
  le' n := measurable_iff_comap_le.mp (by unfold prefixSample; fun_prop)

omit [MeasurableSpace.CountablyGenerated X] [StandardBorelSpace Θ] [Nonempty Θ] in
theorem path_measurable : Measurable[⨆ n, pathInformation Θ X n] (Prod.snd : Θ × (ℕ → X) → ℕ → X) := by
  refine @measurable_pi_iff _ _ _ (⨆ n, pathInformation Θ X n) _ _ |>.mpr fun i => ?_
  have h : Measurable[pathInformation Θ X (i+1)] fun p : Θ × (ℕ → X) => p.2 i := by
    have h₁ : Measurable fun y : Fin (i+1) → X => y ⟨i,by omega⟩ := measurable_pi_apply _
    exact h₁.comp (comap_measurable _)
  exact h.mono (le_iSup (fun n => (pathInformation Θ X n : MeasurableSpace _)) (i+1)) le_rfl

/-- Doob's theorem for identifiable models with independent observations, from GV (2017), Theorem 6.9 and Proposition 6.10, pp. 129–130. The exceptional parameters form a null set of the prior. -/
theorem doob_consistent_iid [TopologicalSpace Θ] [SecondCountableTopology Θ] [OpensMeasurableSpace Θ]
    (π : Measure Θ) [IsFiniteMeasure π] (κ : Kernel Θ X) [IsMarkovKernel κ] (hi : Function.Injective κ) :
    ∀ᵐ θ ∂π, ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => κ θ), ∀ V ∈ 𝓝 θ,
      Tendsto (fun n => condDistrib Prod.fst (fun p : Θ × (ℕ → X) => prefixSample n p.2)
        (π ⊗ₘ pathKernel κ) (prefixSample n x) Vᶜ) atTop (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := exists_recovery κ hi
  refine doob_consistent π (pathKernel κ) (fun n => by unfold prefixSample; fun_prop) (pathInformation Θ X)
    (fun _ => rfl) (fun p => g p.2) (hg.comp path_measurable) ?_
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst) ?_
  exact .of_forall h

end NonparametricBayes
