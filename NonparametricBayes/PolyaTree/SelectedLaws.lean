/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitSelection
public import NonparametricBayes.PolyaTree.MedianTree
public import NonparametricBayes.PolyaTree.SpikeBridgeTheorem

/-! # Selection of splits for posterior laws
Castillo and Mismer, arXiv:1911.12106v2, proof of Theorem 4, pp. 24–26 of the PDF. The selection of splits holds for every version of the posterior on the sample space. The laws drawn from the posterior have densities, and their weighted coefficients tend to zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology unitInterval
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {code : X → ℕ → Bool} {α H c C κ : ℝ}
  {w : ℕ → ℕ → I} {m L : ℕ → ℕ} {Γ : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Γ n)]
  {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)]

/-- The splits of the law on paths. -/
def lawSplit (code : X → ℕ → Bool) (q : ProbabilityMeasure X) (l : List Bool) : ℝ := binaryTransition ((q : Measure X).map code) l

theorem measurable_transition (l : List Bool) :
    Measurable fun p : ProbabilityMeasure (ℕ → Bool) => binaryTransition (p : Measure (ℕ → Bool)) l := by
  have h (j : List Bool) : Measurable fun q : ProbabilityMeasure (ℕ → Bool) => binaryMass (q : Measure (ℕ → Bool)) j :=
    ((sampleOnce _).measurable_coe (measurableSet_binaryCell j)).ennreal_toReal
  exact (h _).div (h _)

theorem measurable_lawSplit (hc : Measurable code) (l : List Bool) : Measurable fun q => lawSplit code q l :=
  (measurable_transition l).comp (measurable_lawCode hc)

theorem measurableSet_near (P : Measure (ℕ → Bool)) (K x : ℝ) (n J : ℕ) :
    MeasurableSet {p : ProbabilityMeasure (ℕ → Bool) | NearSplits P K x n J (binaryTransition (p : Measure (ℕ → Bool)))} := by
  have e : {p : ProbabilityMeasure (ℕ → Bool) | NearSplits P K x n J (binaryTransition (p : Measure (ℕ → Bool)))} =
      ⋂ l : List Bool, {p : ProbabilityMeasure (ℕ → Bool) | if l.length < J then |binaryTransition (p : Measure (ℕ → Bool)) l-binaryTransition P l| ≤
        K*√(2^l.length*x/n) else binaryTransition (p : Measure (ℕ → Bool)) l = 1/2} := by
    ext p
    simp only [mem_iInter]
    rfl
  rw [e]
  refine MeasurableSet.iInter fun l => ?_
  by_cases hl : l.length < J
  · simp only [ite_eq_left hl]
    exact measurableSet_le (continuous_abs.measurable.comp ((measurable_transition l).sub_const _)) measurable_const
  · simp only [ite_eq_right hl]
    exact measurableSet_eq_fun (measurable_transition l) measurable_const

theorem binaryTransition_eq {u : SplitArray} (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1)
    (l : List Bool) :
    binaryTransition (dirichletTree Bool u) l = u l false := by
  have h := binaryFlow_tree hu
  have hp : 0 < binaryMass (dirichletTree Bool u) l := by
    rw [h.eq_splitMass]
    refine splitMass_pos (fun j => ⟨(hu j).1 false,?_⟩) l
    have h₁ := (hu j).2
    rw [Fintype.sum_bool] at h₁
    linarith [(hu j).1 true]
  rw [binaryTransition,(h.2 l).2.2.1,mul_div_cancel_left₀ _ hp.ne']

/-- With high posterior probability, a law drawn from the posterior has accurate splits above the cutoff and fair splits below it. -/
theorem exists_law_selection {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0)
    (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) :
    ∃ G ≥ (1:ℝ), ∃ K > (0:ℝ), ∃ J : ℕ → ℕ, Tendsto (fun n : ℕ => (2:ℝ)^J n*(log n/n)) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C →
        (S n ∘ₘ sampleLaw (profileLaw μ f) n)
          {q | ¬NearSplits ((profileLaw μ f).map code) K (log n) n (J n) (lawSplit code q)} ≤ ENNReal.ofReal ε := by
  let C₁ := max C (H/(2*c))
  have hC₁ : c ≤ C₁ := hC.trans (le_max_left _ _)
  have hC₀ : 0 < C₁ := hc₀.trans_le hC₁
  obtain ⟨κ₀,hκ₀,ht⟩ :=
      exists_beta_thick ha (η := c/(4*C₁)) (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; linarith)
  obtain ⟨G,hG,K,hK,J,hJ,hJ₁,h⟩ := exists_split_selection hα hc₀ hC₀ ha hκ₀ ht hκ hw hm
  refine ⟨G,hG,K,hK,J,hJ,hJ₁.mono fun n h => ⟨h.1,h.2.1⟩,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with n h₁ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  let T := profileLaw μ f
  have hT : IsProbabilityMeasure T := hi
  have hi₁ : IsProbabilityMeasure (T.map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  let ρ := spikeTree (w n) (dirichletLaw a)
  have hρ : InteriorSplits ρ := interiorSplits_spikeTree (w n) (dirichlet_interior ha)
  let A := {p : ProbabilityMeasure (ℕ → Bool) | NearSplits (T.map code) K (log n) n (J n) (binaryTransition (p : Measure (ℕ → Bool)))}
  have hA : MeasurableSet A := measurableSet_near _ _ _ _ _
  have he :=
      map_lawCode_eq_bind_sampleLaw hρ
        (finiteDepth_spikeTree (D := L n+1) (fun k hk => hw₁ n k hk) (dirichletLaw a)) hc hg hμ
          (hΓ n)
    (T := T) (withDensity_absolutelyContinuous _ _) (hS n)
  have hm : nodeLawPosterior ρ n ∘ₘ sampleLaw (T.map code) n =
      (nodePosterior ρ n ∘ₘ sampleLaw (T.map code) n).map (treeLawMap Bool) := by
    ext B hB
    rw [Measure.map_apply measurable_treeLawMap hB,Measure.bind_apply hB (nodeLawPosterior ρ n).aemeasurable,
      Measure.bind_apply (measurable_treeLawMap hB) (nodePosterior ρ n).aemeasurable]
    exact lintegral_congr fun y => Kernel.map_apply' _ measurable_treeLawMap _ hB
  change (S n ∘ₘ sampleLaw T n) (lawCode code ⁻¹' Aᶜ) ≤ _
  rw [← Measure.map_apply (measurable_lawCode hc) hA.compl,he,hm,Measure.map_apply measurable_treeLawMap hA.compl]
  refine (h₁ _ (hf.regularPathTruth_map_profileLaw hc hμ hc₀)).trans' (measure_mono_ae ?_)
  filter_upwards [posterior_interior hρ (sampleLaw (T.map code) n)] with u hu hu₁ hu₂
  refine hu₁ fun l => ?_
  have h₂ := hu₂ l
  have e : binaryTransition (treeLawMap Bool u : Measure (ℕ → Bool)) l = u l false :=
      binaryTransition_eq hu l
  rw [e]
  by_cases hl : l.length < J n
  · rw [ite_eq_left hl] at h₂ ⊢
    exact h₂
  · rw [ite_eq_right hl] at h₂ ⊢
    rw [h₂]
    rfl

omit [IsProbabilityMeasure μ] in
/-- The laws drawn from the posterior have densities, and their scaled errors decay relative to every positive envelope. -/
theorem ae_ae_absolutelyContinuous_and_weightedNull_lawHaar {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i)
    (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0) (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) (n : ℕ) {f : X → ℝ}
    (hf : HaarRegular μ code f α H c C) :
    ∀ᵐ y ∂sampleLaw (profileLaw μ f) n, ∀ᵐ q : ProbabilityMeasure X ∂S n y, (q : Measure X) ≪ μ ∧
      WeightedNull (fun l : List Bool => v l.length) (lawHaar (fun i => code (y i)) (L n) (lawCode code q)) := by
  have hi := hf.density.isProbabilityMeasure_profileLaw
  let ρ := spikeTree (w n) (dirichletLaw a)
  have hρ : InteriorSplits ρ := interiorSplits_spikeTree (w n) (dirichlet_interior ha)
  have hD := finiteDepth_spikeTree (D := L n+1) (fun k hk => hw₁ n k hk) (dirichletLaw a)
  filter_upwards
      [ae_map_lawCode_eq_nodeLawPosterior hρ hD hc hg hμ (hΓ n) (T := profileLaw μ f)
        (withDensity_absolutelyContinuous _ _) (hS n)] with y hy
  let z : TreeData n := fun i => code (y i)
  let Q := nodePosterior ρ n z
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  have f₁ : MeasurePreserving (treeLawMap Bool) Q (nodeLawPosterior ρ n z) :=
    ⟨measurable_treeLawMap,(Kernel.map_apply _ measurable_treeLawMap _).symm⟩
  have f₂ : MeasurePreserving (lawCode code) (S n y) (nodeLawPosterior ρ n z) := ⟨measurable_lawCode hc,hy⟩
  have e₂ : ∀ᵐ u ∂Q, WeightedNull (fun l : List Bool => v l.length) (lawHaar z (L n) (treeLawMap Bool u)) := by
    have h₄ := posterior_interior hρ (Measure.dirac z)
    rw [Measure.dirac_bind (Kernel.measurable _)] at h₄
    filter_upwards [h₄,ae_eq_fairSplit ha (hw₁ n) z] with u hu hu₁
    refine weightedNull_null_of_deep hr fun k => ⟨L n+1,fun l hl => ?_⟩
    have h₅ : lawHaar z (L n) (treeLawMap Bool u) l = 0 := by
      have h₆ : haarMass (binaryMass (dirichletTree Bool u)) l = 0 := by
        rw [flow_haar_eq (binaryFlow_tree hu),hu₁ l hl]
        simp [fairSplit]
      rw [lawHaar,ite_eq_right (by lia : ¬l.length ≤ L n),sub_zero]
      change _*haarMass (binaryMass (dirichletTree Bool u)) l = 0
      rw [h₆,mul_zero]
    rw [h₅,abs_zero]
    exact mul_nonneg (by positivity) (hr l).le
  have g₁ := f₂.quasiMeasurePreserving.ae (weightedNull_transfer f₁ (measurable_lawHaar z (L n)) e₂)
  have hN : MeasurableSet {q : ProbabilityMeasure (ℕ → Bool) | (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool} :=
    (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
  have e₃ : ∀ᵐ p : ProbabilityMeasure (ℕ → Bool) ∂nodeLawPosterior ρ n z, (p : Measure (ℕ → Bool)) ≪ uniformPaths Bool := by
    rw [← f₁.map_eq]
    exact (ae_map_iff measurable_treeLawMap.aemeasurable hN).mpr
        (ae_absolutelyContinuous_posterior hρ hD z)
  filter_upwards [g₁,f₂.quasiMeasurePreserving.ae e₃] with q h₁ h₂
  refine ⟨absolutelyContinuous_of_generating_map hc hg ?_,h₁⟩
  rw [hμ]
  exact h₂

end NonparametricBayes
