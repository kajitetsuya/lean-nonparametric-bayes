/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeRate
public import NonparametricBayes.PolyaTree.CodedDensityRate
public import NonparametricBayes.PolyaTree.CodedExistence

/-! # Laws of finite-depth trees
Castillo and Mismer, arXiv:1911.12106v2, pp. 5–9 of the PDF. If the splits below some depth are fair, the law of the tree is equivalent to the uniform law. The data under every absolutely continuous truth are then dominated by the prior predictive law, so the bounds hold for every version of the posterior. The laws can live on any space with a generating binary code.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

section Finite

variable {u : SplitArray} {D : ℕ}

theorem tree_tail_eq (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1)
    (hD : ∀ l, D ≤ l.length → u l = fairSplit)
    (x : ℕ → Bool) {k : ℕ} (hk : D ≤ k) :
    2^k*dirichletTree Bool u (pathCell x k) = 2^D*dirichletTree Bool u (pathCell x D) := by
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h₁ : pathCell x (k+1) = binaryCell (x k::pathNode x k) :=
        (binaryCell_eq_pathCell x (k+1)).symm
    rw [h₁,measure_dirichletTree_binaryCell_eq hu,hD _ (by rw [length_pathNode_eq];exact hk),
        binaryCell_eq_pathCell,← ih,pow_succ]
    have h₂ : (2:ℝ≥0∞)*ENNReal.ofReal (fairSplit (x k)) = 1 := by
      rw [fairSplit,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul two_pos.le]
      norm_num
    calc _ = 2^k*dirichletTree Bool u (pathCell x k)*(2*ENNReal.ofReal (fairSplit (x k))) := by ring
      _ = _ := by rw [h₂,mul_one]

theorem tree_cell_pos (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1) (x : ℕ → Bool) (k : ℕ) :
    0 < dirichletTree Bool u (pathCell x k) := by
  induction k with
  | zero =>
    have h : pathCell x 0 = univ := by
      ext y
      simp [pathCell]
    rw [h,measure_univ]
    exact one_pos
  | succ k ih =>
    rw [← binaryCell_eq_pathCell]
    change 0 < dirichletTree Bool u (binaryCell (x k::pathNode x k))
    rw [measure_dirichletTree_binaryCell_eq hu,binaryCell_eq_pathCell]
    exact ENNReal.mul_pos ih.ne' (ENNReal.ofReal_pos.mpr ((hu _).1 _)).ne'

/-- The law of a finite-depth tree is equivalent to the uniform law. -/
theorem tree_equivalent (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1) (hD : ∀ l, D ≤ l.length → u l = fairSplit) :
    dirichletTree Bool u ≪ uniformPaths Bool ∧ uniformPaths Bool ≪ dirichletTree Bool u := by
  have hc (n : ℕ) : pathScale Bool n ≠ ∞ := (pathScale_mem_Ioo_zero Bool n).2.ne
  have hs (n : ℕ) : pathScale Bool n = 2^n := by simp [pathScale]
  have h₁ : dirichletTree Bool u ≪ uniformPaths Bool := by
    refine absolutelyContinuous_path_of_energy hc uniformPaths_cell_eq_one
        (lt_of_le_of_lt (b := (2^D)^2) ?_ (by finiteness))
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop D] with k hk
    refine (lintegral_mono (g := fun _ => ((2:ℝ≥0∞)^D)^2) fun x => ?_).trans (by simp)
    rw [hs,tree_tail_eq hu hD x hk]
    exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' prob_le_one) 2
  refine ⟨h₁,?_⟩
  have h₂ : ∀ᵐ x ∂uniformPaths Bool, (dirichletTree Bool u).rnDeriv (uniformPaths Bool) x ≠ 0 := by
    filter_upwards [tendsto_path_density h₁ hc uniformPaths_cell_eq_one] with x hx
    have h₃ : Tendsto (fun k => pathScale Bool k*dirichletTree Bool u (pathCell x k)) atTop
        (𝓝 (2^D*dirichletTree Bool u (pathCell x D))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop D] with k hk
      rw [hs,tree_tail_eq hu hD x hk]
    rw [tendsto_nhds_unique hx h₃]
    exact (ENNReal.mul_pos (by simp) (tree_cell_pos hu x D).ne').ne'
  have h₄ := withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable h₂
  rwa [Measure.withDensity_rnDeriv_eq _ _ h₁] at h₄

end Finite

variable {ρ : List Bool → Measure (Bool → ℝ)} [∀ l, IsProbabilityMeasure (ρ l)] {D : ℕ}

/-- The splits are fair from some depth on. -/
def FiniteDepth (ρ : List Bool → Measure (Bool → ℝ)) (D : ℕ) : Prop :=
  ∀ l, D ≤ l.length → ∀ᵐ p ∂ρ l, p = fairSplit

theorem prior_equivalent (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D) :
    ∀ᵐ u ∂nodePrior ρ, dirichletTree Bool u ≪ uniformPaths Bool ∧ uniformPaths Bool ≪ dirichletTree Bool u := by
  have h₁ : ∀ᵐ u ∂nodePrior ρ, ∀ l, D ≤ l.length → u l = fairSplit := by
    refine ae_all_iff.mpr fun l => ?_
    by_cases hl : D ≤ l.length
    · filter_upwards [(measurePreserving_eval_infinitePi ρ l).quasiMeasurePreserving.ae (hD l hl)] with u hu _ using hu
    · exact ae_of_all _ fun _ h => absurd h hl
  filter_upwards [nodePrior_interior hρ,h₁] with u hu hu₁ using tree_equivalent hu hu₁

/-- For every sample, the posterior trees are absolutely continuous with respect to the uniform law. -/
theorem ae_absolutelyContinuous_posterior (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D) {n : ℕ}
    (y : TreeData n) :
    ∀ᵐ u ∂nodePosterior ρ n y, dirichletTree Bool u ≪ uniformPaths Bool := by
  rw [nodePosterior_apply]
  have h₁ (l : List Bool) : splitUpdate (ρ l) (routedLabels y l) ≪ ρ l :=
      absolutelyContinuous_weightedUpdate (lintegral_categoricalWeight_mem_Ioo_zero (hρ l) _)
  exact (prior_equivalent (fun l => (h₁ l).ae_le (hρ l)) fun l hl => (h₁ l).ae_le (hD l hl)).mono fun _ h => h.1

/-- The prior law of the tree measure. -/
def nodeLawPrior (ρ : List Bool → Measure (Bool → ℝ)) [∀ l, IsProbabilityMeasure (ρ l)] :
    Measure (ProbabilityMeasure (ℕ → Bool)) := (nodePrior ρ).map (treeLawMap Bool)

theorem isProbabilityMeasure_nodeLawPrior (ρ : List Bool → Measure (Bool → ℝ))
    [∀ l, IsProbabilityMeasure (ρ l)] :
    IsProbabilityMeasure (nodeLawPrior ρ) :=
  ⟨by rw [nodeLawPrior,Measure.map_apply measurable_treeLawMap .univ,preimage_univ,measure_univ]⟩
attribute [instance] isProbabilityMeasure_nodeLawPrior

/-- The posterior law of the tree measure. -/
def nodeLawPosterior (ρ : List Bool → Measure (Bool → ℝ)) [∀ l, IsProbabilityMeasure (ρ l)] (n : ℕ) :
    Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool)) := (nodePosterior ρ n).map (treeLawMap Bool)

theorem isMarkovKernel_nodeLawPosterior (ρ : List Bool → Measure (Bool → ℝ))
    [∀ l, IsProbabilityMeasure (ρ l)] (n : ℕ) :
    IsMarkovKernel (nodeLawPosterior ρ n) := Kernel.IsMarkovKernel.map _ measurable_treeLawMap
attribute [instance] isMarkovKernel_nodeLawPosterior

theorem nodeLawPosterior_isPosterior (hρ : InteriorSplits ρ) (n : ℕ) :
    IsPosterior (nodeLawPrior ρ) (sampleIID (ℕ → Bool) n) (nodeLawPosterior ρ n) :=
  (nodePosterior_isPosterior hρ n).map_parameter measurable_treeLawMap (L := sampleIID (ℕ → Bool) n) fun _ => rfl

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

/-- The data are dominated by the prior predictive law. -/
theorem absolutelyContinuous_node_domination (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D)
    (hP : P ≪ uniformPaths Bool) (n : ℕ) :
    sampleLaw P n ≪ sampleIID (ℕ → Bool) n ∘ₘ nodeLawPrior ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  rw [Measure.bind_apply hs (sampleIID (ℕ → Bool) n).aemeasurable,nodeLawPrior,
    lintegral_map ((sampleIID (ℕ → Bool) n).measurable_coe hs) measurable_treeLawMap] at h
  have h₁ := (lintegral_eq_zero_iff (((sampleIID (ℕ → Bool) n).measurable_coe hs).comp measurable_treeLawMap)).mp h
  obtain ⟨u,hu₁,hu₂⟩ := (h₁.and (prior_equivalent hρ hD)).exists
  exact absolutelyContinuous_pi_sigma (fun _ : Fin n => hP.trans hu₂.2) hu₁

section Code

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : Measure X}
    [IsProbabilityMeasure T] {Γ : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Γ] {code : X → ℕ → Bool} {n : ℕ}

omit [IsProbabilityMeasure μ] in
/-- Every version of the posterior has the averaged law of the tree posterior. -/
theorem map_lawCode_eq_bind_sampleLaw (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D)
    (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hΓ : Γ.map (lawCode code) = nodeLawPrior ρ) (hT : T ≪ μ) {R : Kernel (Fin n → X) (ProbabilityMeasure X)}
    [IsMarkovKernel R] (hR : IsPosterior Γ (sampleIID X n) R) :
    (R ∘ₘ sampleLaw T n).map (lawCode code) = nodeLawPosterior ρ n ∘ₘ sampleLaw (T.map code) n := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  have ht : IsProbabilityMeasure (T.map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hd : T.map code ≪ uniformPaths Bool := by
    rw [← hμ]
    exact hT.map hc
  let E := fun (y : Fin n → X) (i : Fin n) => code (y i)
  have he : Measurable E := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hw : IsPosterior (Γ.map (lawCode code)) (sampleIID (ℕ → Bool) n) (nodeLawPosterior ρ n) := by
    have h₁ : ∀ Q : Measure (ProbabilityMeasure (ℕ → Bool)), [SFinite Q] → Q = nodeLawPrior ρ →
        IsPosterior Q (sampleIID (ℕ → Bool) n) (nodeLawPosterior ρ n) := by
      rintro _ _ rfl
      exact nodeLawPosterior_isPosterior hρ n
    exact h₁ _ hΓ
  have hq (q : ProbabilityMeasure X) : (sampleIID X n q).map E = sampleIID (ℕ → Bool) n (lawCode code q) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => (q : Measure X)) (f := fun _ => code) fun _ => hc.aemeasurable
  have hv : (sampleLaw T n).map E = sampleLaw (T.map code) n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => T) (f := fun _ => code) fun _ => hc.aemeasurable
  have hu : (sampleLaw T n).map E ≪ sampleIID (ℕ → Bool) n ∘ₘ Γ.map (lawCode code) := by
    rw [hΓ,hv]
    exact absolutelyContinuous_node_domination hρ hD hd n
  have hy :=
      posterior_generating_map (measurable_lawCode hc) he (generating_map_product_eq hc hg _) hq hR
        hw hu
  change (Measure.bind (sampleLaw T n) R).map (lawCode code) = Measure.bind (sampleLaw (T.map code) n) (nodeLawPosterior ρ n)
  rw [Measure.map_bind R.aemeasurable (measurable_lawCode hc).aemeasurable,← hv,
    Measure.bind_map he.aemeasurable (nodeLawPosterior ρ n).aemeasurable]
  exact Measure.bind_congr_right hy

/-- The averaged posterior probability of a density error is at most the probability of an error on some cell. -/
theorem node_density_error_le (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hΓ : Γ.map (lawCode code) = nodeLawPrior ρ) (hT : T ≪ μ) {R : Kernel (Fin n → X) (ProbabilityMeasure X)}
    [IsMarkovKernel R] (hR : IsPosterior Γ (sampleIID X n) R) (δ : ℝ) :
    (R ∘ₘ sampleLaw T n) (densitySupBall μ T δ)ᶜ ≤ (nodePosterior ρ n ∘ₘ sampleLaw (T.map code) n)
      {u | ¬∀ l, |2^l.length*binaryMass (dirichletTree Bool u) l-2^l.length*binaryMass (T.map code) l| ≤ δ} := by
  have ht : IsProbabilityMeasure (T.map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hd : T.map code ≪ uniformPaths Bool := by
    rw [← hμ]
    exact hT.map hc
  have hf := measurable_lawCode hc
  let A := pathSupBall (T.map code) δ
  have hA : MeasurableSet A := measurableSet_pathSupBall _ _
  let N := {q : ProbabilityMeasure (ℕ → Bool) | (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool}
  have hN : MeasurableSet N := (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
  have he := map_lawCode_eq_bind_sampleLaw hρ hD hc hg hμ hΓ hT hR
  have hl : ∀ᵐ u ∂(nodePosterior ρ n ∘ₘ sampleLaw (T.map code) n), treeLawMap Bool u ∈ N := by
    refine ae_iff.mpr ?_
    change (nodePosterior ρ n ∘ₘ sampleLaw (T.map code) n) (treeLawMap Bool ⁻¹' N)ᶜ = 0
    rw [Measure.bind_apply (measurable_treeLawMap hN).compl (nodePosterior ρ n).aemeasurable]
    exact (lintegral_congr fun y => ae_iff.mp (ae_absolutelyContinuous_posterior hρ hD y)).trans
        (by simp)
  have hm : nodeLawPosterior ρ n ∘ₘ sampleLaw (T.map code) n =
      (nodePosterior ρ n ∘ₘ sampleLaw (T.map code) n).map (treeLawMap Bool) := by
    ext S hS
    rw [Measure.map_apply measurable_treeLawMap hS,Measure.bind_apply hS (nodeLawPosterior ρ n).aemeasurable,
      Measure.bind_apply (measurable_treeLawMap hS) (nodePosterior ρ n).aemeasurable]
    exact lintegral_congr fun y => Kernel.map_apply' _ measurable_treeLawMap _ hS
  have h₁ : (densitySupBall μ T δ)ᶜ ⊆ lawCode code ⁻¹' (A ∩ N)ᶜ := by
    intro q hq hq'
    refine hq ?_
    have h₂ : (q : Measure X) ≪ μ := by
      refine absolutelyContinuous_of_generating_map hc hg ?_
      rw [hμ]
      exact hq'.2
    refine densityClose_coded_event hc hg hT h₂ ?_
    rw [hμ]
    exact hq'.1
  refine (measure_mono h₁).trans ?_
  rw [← Measure.map_apply hf (hA.inter hN).compl,he,hm,Measure.map_apply measurable_treeLawMap (hA.inter hN).compl]
  refine measure_mono_ae ?_
  filter_upwards [hl] with u hu hu₁ hu₂
  exact hu₁ ⟨densityClose_of_prefix hd hu hu₂,hu⟩

omit [IsProbabilityMeasure Γ] in
/-- The prior can be realized on the coded space. -/
theorem exists_node_prior_eq (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D)
    (hc : MeasurableEmbedding code)
    (hμ : μ.map code = uniformPaths Bool) :
    ∃ Q : ProbabilityMeasure (ProbabilityMeasure X), (Q : Measure _).map (lawCode code) = nodeLawPrior ρ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨d,hd,he⟩ := hc.exists_measurable_extend measurable_id (fun _ => hX)
  let f := fun q : ProbabilityMeasure (ℕ → Bool) => q.map d
  have hf : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
      (fun q : ProbabilityMeasure (ℕ → Bool) => (q : Measure (ℕ → Bool)).map d) ?_)
    intro s h
    simp_rw [Measure.map_apply hd h]
    exact (sampleOnce _).measurable_coe (hd h)
  have hp : IsProbabilityMeasure ((nodeLawPrior ρ).map f) :=
    ⟨by rw [Measure.map_apply hf .univ,preimage_univ,measure_univ]⟩
  have hset : MeasurableSet {q : ProbabilityMeasure (ℕ → Bool) | (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool} :=
    (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
  have hq : ∀ᵐ q : ProbabilityMeasure (ℕ → Bool) ∂nodeLawPrior ρ, (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool :=
    (ae_map_iff measurable_treeLawMap.aemeasurable hset).mpr ((prior_equivalent hρ hD).mono fun _ h => h.1)
  have hr : ∀ᵐ y ∂uniformPaths Bool, y ∈ range code := by
    rw [← hμ]
    exact (ae_map_iff (p := fun y => y ∈ range code) hc.measurable.aemeasurable
      hc.measurableSet_range).mpr (ae_of_all _ fun _ => mem_range_self _)
  refine ⟨⟨_,hp⟩,?_⟩
  change ((nodeLawPrior ρ).map f).map (lawCode code) = _
  rw [Measure.map_map (measurable_lawCode hc.measurable) hf]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hq] with q hq'
  apply Subtype.ext
  change ((q : Measure (ℕ → Bool)).map d).map code = q
  rw [Measure.map_map hc.measurable hd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hq'.ae_le hr] with y hy
  obtain ⟨x,rfl⟩ := hy
  exact congrArg code (congrFun he x)

/-- A version of the posterior exists on the coded space. -/
theorem exists_node_posterior (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hΓ : Γ.map (lawCode code) = nodeLawPrior ρ) (n : ℕ) [MeasurableSpace.CountablyGenerated (Fin n → X)] :
    ∃ R : Kernel (Fin n → X) (ProbabilityMeasure X), ∃ _ : IsMarkovKernel R, IsPosterior Γ (sampleIID X n) R := by
  have hset : MeasurableSet {q : ProbabilityMeasure (ℕ → Bool) | (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool} :=
    (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
  have hq : ∀ᵐ q : ProbabilityMeasure (ℕ → Bool) ∂Γ.map (lawCode code), (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool := by
    rw [hΓ]
    exact (ae_map_iff measurable_treeLawMap.aemeasurable hset).mpr ((prior_equivalent hρ hD).mono fun _ h => h.1)
  obtain ⟨w,hw,he⟩ := exists_joint_density (sampleIID X n) (Measure.pi fun _ : Fin n => μ)
  refine ⟨updateKernel Γ w hw (Kernel.const _ Γ),inferInstance,
    isPosterior_updateKernel (ν := Measure.pi fun _ : Fin n => μ) hw ?_ _⟩
  filter_upwards [ae_of_ae_map (measurable_lawCode hc).aemeasurable hq] with q hq'
  have h₁ : (q : Measure X) ≪ μ := by
    refine absolutelyContinuous_of_generating_map hc hg ?_
    rw [hμ]
    exact hq'
  exact he q (absolutelyContinuous_pi_sigma fun _ : Fin n => h₁)

end Code

end NonparametricBayes
