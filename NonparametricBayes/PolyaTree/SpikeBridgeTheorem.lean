/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeBridge
public import NonparametricBayes.PolyaTree.SpikeTreeTheorem
public import NonparametricBayes.PolyaTree.MultiscaleSupport

/-! # The weak limit under the printed priors
Castillo and Mismer, arXiv:1911.12106v2, (20)–(29) and Theorem 3, pp. 10–12 of the PDF. The first
levels have weight one, and the later ones have exponential weights. The envelope is positive at
every level, it grows faster than the square root of the depth, and its value at the last flat level
grows faster than √(log n). It is also nondecreasing. The printed statement does not list this last
condition, but the proof uses it on p. 23. The result holds for every version of the posterior and
uniformly over a class of Haar coefficients. The limit is the Gaussian bridge of the truth, whose
finite contrasts are identified in `bridge_contrasts_charFun_eq`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_slabUniformLaw

/-- A nondecreasing envelope satisfies the gap condition if it does at the last flat level. -/
theorem GapEnvelope.of_monotone {v : ℕ → ℝ} {m L : ℕ → ℕ} (hv : ∀ k, 0 < v k) (hv₁ : Monotone v)
    (hr : Tendsto (fun k : ℕ => v k/√k) atTop atTop) (hm : Tendsto (fun n : ℕ => v (m n)/√(log n)) atTop atTop) :
    GapEnvelope v m L := by
  refine ⟨hv,fun A => ?_,fun A => ?_⟩
  · filter_upwards [hr.eventually_ge_atTop A,eventually_ge_atTop 1] with k h₁ h₂
    exact (le_div_iff₀ (sqrt_pos.mpr (by exact_mod_cast h₂))).mp h₁
  · have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hm.eventually_ge_atTop A,hl.eventually_gt_atTop 0] with n h₁ h₂ k hk _
    exact ((le_div_iff₀ (sqrt_pos.mpr h₂)).mp h₁).trans (hv₁ hk.le)

attribute [local instance] isProbabilityMeasure_normalRows

section Code

variable {X : Type*} [mX : MeasurableSpace X] {code : X → ℕ → Bool}

/-- Haar coefficients of a law, centered at the empirical coefficients up to depth `L` and scaled by the square root of the sample size. The center is zero beyond `L`. The sign of the Haar functions is opposite to the one in the source, which changes every coefficient and its limit together. -/
def lawHaar {n : ℕ} (y : TreeData n) (L : ℕ) (q : ProbabilityMeasure (ℕ → Bool)) (l : List Bool) : ℝ :=
  √n*(haarMass (binaryMass (q : Measure (ℕ → Bool))) l-if l.length ≤ L then empiricalHaar y l else 0)

theorem measurable_lawHaar {n : ℕ} (y : TreeData n) (L : ℕ) (l : List Bool) : Measurable fun q => lawHaar y L q l := by
  have h (j : List Bool) : Measurable fun q : ProbabilityMeasure (ℕ → Bool) => binaryMass (q : Measure (ℕ → Bool)) j :=
    ((sampleOnce _).measurable_coe (measurableSet_binaryCell j)).ennreal_toReal
  exact ((((h _).sub (h _)).const_mul _).sub_const _).const_mul _

/-- Separation for the law posterior implies separation for the tree posterior. -/
theorem weightedSeparated_nodePosterior {n : ℕ} {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {w : ℕ → I}
    {L : ℕ} (hw : ∀ k, L < k → w k = 0)
    {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) {P : Measure (ℕ → Bool)} (y : TreeData n) {ε : ℝ}
    (hP : ∀ᵐ s ∂slabUniformLaw a,
      WeightedNull (fun l : List Bool => v l.length) (bridgeHaar P (normalArray s)))
    {S : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure S] (hc : Measurable code)
    (hS : S.map (lawCode code) = nodeLawPosterior (spikeTree w (dirichletLaw a)) n y)
    (h : WeightedSeparated (fun l : List Bool => v l.length) ε S (fun q => lawHaar y L (lawCode code q)) (normalRows (List Bool)) (bridgeHaar P)) :
    WeightedSeparated (fun l : List Bool => v l.length) ε (nodePosterior (spikeTree w (dirichletLaw a)) n y)
      (smoothedTree y L) (slabUniformLaw a) fun s => bridgeHaar P (normalArray s) := by
  obtain ⟨F,hF,h₁⟩ := h
  refine ⟨F,hF,?_⟩
  let Q := nodePosterior (spikeTree w (dirichletLaw a)) n y
  let r := fun l : List Bool => v l.length
  have hr (l : List Bool) : 0 < r l := hv _
  have e₁ : ∀ᵐ u ∂Q, lawHaar y L (treeLawMap Bool u) = smoothedTree y L u := by
    have h₄ :=
        posterior_interior (interiorSplits_spikeTree w (dirichlet_interior ha)) (Measure.dirac y)
    rw [Measure.dirac_bind (Kernel.measurable _)] at h₄
    filter_upwards [h₄] with u hu
    funext l
    rw [lawHaar,smoothedTree,splitHaar,haarMass,haarMass,← (binaryFlow_tree hu).eq_splitMass,
        ← (binaryFlow_tree hu).eq_splitMass]
    rfl
  have e₂ : ∀ᵐ u ∂Q, WeightedNull r (lawHaar y L (treeLawMap Bool u)) := by
    filter_upwards [e₁,ae_eq_fairSplit ha hw y] with u hu hu₁
    rw [hu]
    refine weightedNull_null_of_deep hr fun k => ⟨L+1,fun l hl => ?_⟩
    rw [smoothedTree_eq_zero y hu₁ l hl,abs_zero]
    exact mul_nonneg (by positivity) (hr l).le
  have f₁ : MeasurePreserving (treeLawMap Bool) Q (nodeLawPosterior (spikeTree w (dirichletLaw a)) n y) :=
    ⟨measurable_treeLawMap,(Kernel.map_apply _ measurable_treeLawMap _).symm⟩
  have f₂ : MeasurePreserving (lawCode code) S (nodeLawPosterior (spikeTree w (dirichletLaw a)) n y) :=
    ⟨measurable_lawCode hc,hS⟩
  have f₃ : MeasurePreserving normalArray (slabUniformLaw a) (normalRows (List Bool)) :=
      ⟨measurable_normalArray,slabUniformLaw_normal_eq a⟩
  have g₀ := weightedNull_transfer f₁ (measurable_lawHaar y L) e₂
  have g₁ := hF.integral_transfer hr f₁ (measurable_lawHaar y L) e₂
  have g₂ := hF.integral_transfer hr f₂ (measurable_lawHaar y L) (f₂.quasiMeasurePreserving.ae g₀)
  have g₃ := hF.integral_transfer hr f₃ (measurable_bridgeHaar P) hP
  have g₄ : ∫ u, F (smoothedTree y L u) ∂Q = ∫ u, F (lawHaar y L (treeLawMap Bool u)) ∂Q :=
    integral_congr_ae (e₁.mono fun u hu => congrArg F hu.symm)
  change ε < |(∫ u, F (smoothedTree y L u) ∂Q)-_|
  rw [g₄,← g₁,g₂,← g₃]
  exact h₁

variable {μ : Measure X} [IsProbabilityMeasure μ] {Γ : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Γ n)]
    {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)] {α H c C κ : ℝ} {w : ℕ → ℕ → I}
    {v : ℕ → ℝ} {m L : ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
/-- Almost every sample has the tree posterior as the coded posterior. -/
theorem ae_map_lawCode_eq_nodeLawPosterior {ρ : List Bool → Measure (Bool → ℝ)}
    [∀ l, IsProbabilityMeasure (ρ l)] {D n : ℕ}
    {T : Measure X} [IsProbabilityMeasure T] {G : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure G]
    (hρ : InteriorSplits ρ) (hD : FiniteDepth ρ D) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hΓ : G.map (lawCode code) = nodeLawPrior ρ) (hT : T ≪ μ) {R : Kernel (Fin n → X) (ProbabilityMeasure X)}
    [IsMarkovKernel R] (hR : IsPosterior G (sampleIID X n) R) :
    ∀ᵐ y ∂sampleLaw T n, (R y).map (lawCode code) = nodeLawPosterior ρ n fun i => code (y i) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  have ht : IsProbabilityMeasure (T.map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hd : T.map code ≪ uniformPaths Bool := by
    rw [← hμ]
    exact hT.map hc
  let E := fun (y : Fin n → X) (i : Fin n) => code (y i)
  have he : Measurable E := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hw : IsPosterior (G.map (lawCode code)) (sampleIID (ℕ → Bool) n) (nodeLawPosterior ρ n) := by
    have h₁ : ∀ Q : Measure (ProbabilityMeasure (ℕ → Bool)), [SFinite Q] → Q = nodeLawPrior ρ →
        IsPosterior Q (sampleIID (ℕ → Bool) n) (nodeLawPosterior ρ n) := by
      rintro _ _ rfl
      exact nodeLawPosterior_isPosterior hρ n
    exact h₁ _ hΓ
  have hq (q : ProbabilityMeasure X) : (sampleIID X n q).map E = sampleIID (ℕ → Bool) n (lawCode code q) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => (q : Measure X)) (f := fun _ => code) fun _ => hc.aemeasurable
  have hv : (sampleLaw T n).map E = sampleLaw (T.map code) n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => T) (f := fun _ => code) fun _ => hc.aemeasurable
  have hu : (sampleLaw T n).map E ≪ sampleIID (ℕ → Bool) n ∘ₘ G.map (lawCode code) := by
    rw [hΓ,hv]
    exact absolutelyContinuous_node_domination hρ hD hd n
  exact posterior_generating_map (measurable_lawCode hc) he (generating_map_product_eq hc hg _) hq
      hR hw hu

/-- For every tolerance, the outer probability that a bounded Lipschitz test separates the scaled posterior from the bridge by more than the tolerance is eventually at most the tolerance, uniformly over the class. -/
def UniformWeakLimit (μ : Measure X) (code : X → ℕ → Bool) (S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X))
    (v : ℕ → ℝ) (L : ℕ → ℕ) (α H c C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C →
    sampleLaw (profileLaw μ f) n {y | WeightedSeparated (fun l : List Bool => v l.length) ε (S n y)
      (fun q => lawHaar (fun i => code (y i)) (L n) (lawCode code q)) (normalRows (List Bool)) (bridgeHaar ((profileLaw μ f).map code))} ≤
        ENNReal.ofReal ε

/-- The weak limit for general weights and any beta slab. -/
theorem uniformWeakLimit_spike_tree_bridge {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i)
    (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hm₁ : Tendsto m atTop atTop) (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0)
    (hv : GapEnvelope v m L) (hL₁ : Tendsto L atTop atTop) (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0))
    (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) : UniformWeakLimit μ code S v L α H c C := by
  let C₁ := max C (H/(2*c))
  have hC₁ : c ≤ C₁ := hC.trans (le_max_left _ _)
  have hC₀ : 0 < C₁ := hc₀.trans_le hC₁
  obtain ⟨κ₀,hκ₀,ht⟩ :=
      exists_beta_thick ha (η := c/(4*C₁)) (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; linarith)
  intro ε hε
  filter_upwards [eventually_spike_bridge_le hα hc₀ hC₀ ha hκ₀ ht hκ hw hm hm₁ hw₁ hv hL₁ hL hε]
      with n h₁ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hp := hf.regularPathTruth_map_profileLaw hc hμ hc₀
  let T := profileLaw μ f
  let E := fun (y : Fin n → X) (i : Fin n) => code (y i)
  have he : Measurable E := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hE : (sampleLaw T n).map E = sampleLaw (T.map code) n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => T) (f := fun _ => code) fun _ => hc.aemeasurable
  have hb :=
      ae_weightedNull_bridgeHaar (P := T.map code) hv.pos fun ε hε =>
        (exists_measure_slabUniformLaw_le hα hc₀ hC₀ ha hκ₀ ht hκ hw hm hm₁ hv hL₁ hL hε).imp
    fun N hN => hN _ hp
  let B := {y : TreeData n | WeightedSeparated (fun l : List Bool => v l.length) ε (nodePosterior (spikeTree (w n) (dirichletLaw a)) n y)
    (smoothedTree y (L n)) (slabUniformLaw a) fun s => bridgeHaar (T.map code) (normalArray s)}
  have hT : IsProbabilityMeasure T := hi
  have h₂ :=
      ae_map_lawCode_eq_nodeLawPosterior (interiorSplits_spikeTree (w n) (dirichlet_interior ha))
    (finiteDepth_spikeTree (D := L n+1) (fun k hk => hw₁ n k hk) (dirichletLaw a)) hc hg hμ (hΓ n)
    (T := T) (withDensity_absolutelyContinuous _ _) (hS n)
  calc _ ≤ sampleLaw T n (E ⁻¹' B) := by
        refine measure_mono_ae ?_
        filter_upwards [h₂] with y hy hs
        exact weightedSeparated_nodePosterior ha (hw₁ n) hv.pos (E y) hb hc hy hs
    _ ≤ (sampleLaw T n).map E B := Measure.le_map_apply he.aemeasurable _
    _ ≤ _ := by
        rw [hE]
        exact h₁ _ hp

theorem DeepEnough.eventually_le_log {L : ℕ → ℕ} (hL : DeepEnough L) : ∀ᶠ n : ℕ in atTop,
    1/2*log n ≤ L n := by
  filter_upwards [hL (1/2) (by norm_num),eventually_ge_atTop 1] with n h₁ h₂
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₂
  have h₃ := log_le_log (by positivity) h₁.le
  rw [log_rpow hn₀,log_pow] at h₃
  have h₄ : (L n:ℝ)*log 2 ≤ L n := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_lt_d9])
  linarith

/-- Theorem 3 of the source for nondecreasing envelopes and any beta slab. The condition κ > 2 log 2 replaces a large constant. The random splits are at the parents of depth less than the cutoff, as on p. 7, although (29) also prints the cutoff itself. -/
theorem uniformWeakLimit_balancedDepth {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ) (hm₁ : Tendsto m atTop atTop)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0)) (hv : ∀ k, 0 < v k) (hv₁ : Monotone v)
    (hr : Tendsto (fun k : ℕ => v k/√k) atTop atTop) (hv₂ : Tendsto (fun n : ℕ => v (m n)/√(log n)) atTop atTop)
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) :
      UniformWeakLimit μ code S v balancedDepth α H c C := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := deepEnough_balancedDepth.eventually_le_log
  refine uniformWeakLimit_spike_tree_bridge ha hc hg hμ hα hc₀ hC hκ
      (decayingWeights_flatWeight hκ₀ deepEnough_balancedDepth hm) ?_ hm₁
    (fun n k hk => flatWeight_zero hk.le) (GapEnvelope.of_monotone hv hv₁ hr hv₂) ?_
      tendsto_two_pow_balancedDepth_mul_log hΓ hS
  · filter_upwards [hL,hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hl.eventually_gt_atTop 0] with n h₁ h₂ h₃ k hk
    have h₄ : m n < balancedDepth n := by exact_mod_cast ((div_lt_iff₀ h₃).mp h₂).trans_le h₁
    refine Subtype.ext ?_
    simp only [flatWeight]
    rw [ite_eq_left (hk.trans_lt h₄),ite_eq_left hk]
    rfl
  · exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hL (hl.const_mul_atTop (by norm_num)))

end Code

/-- On the unit interval the priors and their posteriors exist, and they have the stated limit. They are chosen before the class, so the result adapts to α. -/
theorem spikeSlabTree_bernstein_von_mises {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ) {m : ℕ → ℕ}
    (hm₁ : Tendsto m atTop atTop) (hm : Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0)) :
    ∃ G : ℕ → ProbabilityMeasure (ProbabilityMeasure I),
      (∀ n, (G n : Measure _).map (lawCode dyadicCode) =
        nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a))) ∧
      ∃ Q : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (Q n),
        (∀ n, IsPosterior (G n : Measure _) (sampleIID I n) (Q n)) ∧
        ∀ (α H c C : ℝ) (v : ℕ → ℝ), 0 < α → 0 < c → c ≤ C → (∀ k, 0 < v k) → Monotone v →
          Tendsto (fun k : ℕ => v k/√k) atTop atTop → Tendsto (fun n : ℕ => v (m n)/√(log n)) atTop atTop →
          UniformWeakLimit (volume : Measure I) dyadicCode Q v balancedDepth α H c C := by
  have hc := measurableEmbedding_dyadicCode
  have hi (n : ℕ) :=
      interiorSplits_spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichlet_interior ha)
  have hd (n : ℕ) :
      FiniteDepth (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a))
        (balancedDepth n) :=
    finiteDepth_spikeTree (fun _ => flatWeight_zero) _
  choose G hG using fun n => exists_node_prior_eq (μ := (volume : Measure I)) (hi n) (hd n) hc
      map_dyadicCode_eq_uniformPaths
  choose Q hQ hQ₁ using fun n => exists_node_posterior (Γ := (G n : Measure _)) (hi n) (hd n) hc.measurable hc.comap_eq.symm
    map_dyadicCode_eq_uniformPaths (hG n) n
  exact ⟨G,hG,Q,hQ,hQ₁,fun α H c C v hα hc₀ hC hv hv₁ hr hv₂ =>
    uniformWeakLimit_balancedDepth ha hc.measurable hc.comap_eq.symm map_dyadicCode_eq_uniformPaths
      hα hc₀ hC hκ₀ hκ hm₁ hm hv hv₁ hr hv₂ hG hQ₁⟩

end NonparametricBayes
