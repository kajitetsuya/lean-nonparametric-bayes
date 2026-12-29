/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeTails
public import NonparametricBayes.PolyaTree.SpikeWeights
public import NonparametricBayes.PolyaTree.WeightedLaws

/-! # Uniform weak limit of spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, Theorem 3, p. 12, and its proof, pp. 23–24 of the PDF. The scaled posterior, centered at the smoothed empirical measure, converges to the Gaussian bridge in the bounded Lipschitz sense on a weighted sequence space. The convergence is uniform over the class of truths. The bounds are for outer probabilities of the event that some test separates the two laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_slabUniformLaw

theorem measure_fail_mono {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p q : Ω → Prop} (h : ∀ᵐ ω ∂Q, q ω → p ω) :
    Q {ω | ¬p ω} ≤ Q {ω | ¬q ω} := measure_mono_ae (h.mono fun _ h₁ h₂ h₃ => h₂ (h₁ h₃))

/-- Two random sequences that are close with high probability have close test integrals. -/
theorem WeightedTest.compare_le {J Ω : Type*} [Countable J] [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q]
    {r : J → ℝ} {F : (J → ℝ) → ℝ} (hF : WeightedTest r F) (hr : ∀ i, 0 < r i) {X Y : Ω → J → ℝ}
    (hX : ∀ i, Measurable fun ω => X ω i) (hY : ∀ i, Measurable fun ω => Y ω i) (hX₁ : ∀ᵐ ω ∂Q, WeightedNull r (X ω))
    (hY₁ : ∀ᵐ ω ∂Q, WeightedNull r (Y ω)) {η : ℝ} (hη : 0 < η) (h : Q {ω | ¬∀ i, |X ω i-Y ω i| ≤ η*r i} ≤ ENNReal.ofReal η) :
    |(∫ ω, F (X ω) ∂Q)-∫ ω, F (Y ω) ∂Q| ≤ 3*η := by
  let S := toMeasurable Q {ω | ¬∀ i, |X ω i-Y ω i| ≤ η*r i}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS₁ : Q.real S ≤ η := by
    rw [measureReal_def,measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη.le h
  have i₁ := hF.integrable hr hX hX₁
  have i₂ := hF.integrable hr hY hY₁
  have i₃ : Integrable (S.indicator fun _ => (2:ℝ)) Q := (integrable_const 2).indicator hS
  rw [← integral_sub i₁ i₂]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (i₁.sub i₂).abs ((integrable_const η).add i₃) ?_).trans ?_)
  · filter_upwards [hX₁,hY₁] with ω h₁ h₂
    simp only [Pi.sub_apply,Pi.add_apply]
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      have h₃ := (abs_sub (F (X ω)) (F (Y ω))).trans (add_le_add (hF.1 _ h₁) (hF.1 _ h₂))
      linarith
    · rw [indicator_of_notMem hω,add_zero]
      exact hF.2 _ _ h₁ h₂ η hη (not_not.mp fun hc => hω (subset_toMeasurable _ _ hc))
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i₃,integral_const,integral_indicator_const _ hS,probReal_univ,one_smul,smul_eq_mul]
    linarith

/-- The words of length below `N`. -/
def shortWords (N : ℕ) : Finset (List Bool) := (Finset.range N).biUnion binaryLevel

theorem mem_shortWords_iff_length_lt {N : ℕ} {l : List Bool} : l ∈ shortWords N ↔ l.length < N := by
  simp [shortWords,mem_binaryLevel_iff_length_eq]

theorem abs_sub_projectTest_le {x : List Bool → ℝ} {r : List Bool → ℝ} {N : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hr : ∀ l, 0 < r l)
    (h : ∀ l : List Bool, N ≤ l.length → |x l| ≤ η*r l) (l : List Bool) : |x l-projectTest (shortWords N) x l| ≤ η*r l := by
  by_cases hl : l ∈ (shortWords N : Set (List Bool))
  · rw [projectTest,indicator_of_mem hl,sub_self,abs_zero]
    exact mul_nonneg hη (hr l).le
  · rw [projectTest,indicator_of_notMem hl,sub_zero]
    exact h l (not_lt.mp fun h' => hl (Finset.mem_coe.mpr (mem_shortWords_iff_length_lt.mpr h')))

theorem measurable_project {Ω : Type*} [MeasurableSpace Ω] {X : Ω → List Bool → ℝ} (hX : ∀ l, Measurable fun ω => X ω l)
    (S : Finset (List Bool)) (l : List Bool) : Measurable fun ω => projectTest S (X ω) l := by
  by_cases hl : l ∈ (S : Set (List Bool))
  · simp only [projectTest,indicator_of_mem hl]
    exact hX l
  · simp only [projectTest,indicator_of_notMem hl]
    exact measurable_const

/-- Scaled coefficients of a tree, centered at the empirical coefficients up to depth `L` and at zero below. -/
def smoothedTree {n : ℕ} (y : TreeData n) (L : ℕ) (u : SplitArray) (l : List Bool) : ℝ :=
  √n*(splitHaar (fun j => u j false) l-if l.length ≤ L then empiricalHaar y l else 0)

theorem smoothedTree_eq {n : ℕ} (y : TreeData n) {L : ℕ} (u : SplitArray) {l : List Bool} (hl : l.length ≤ L) :
    smoothedTree y L u l = treeHaar y u l := by rw [smoothedTree,ite_eq_left hl,treeHaar]

theorem measurable_smoothedTree {n : ℕ} (y : TreeData n) (L : ℕ) (l : List Bool) : Measurable fun u => smoothedTree y L u l :=
  ((measurable_splitHaar (fun j => (measurable_pi_apply false).comp (measurable_pi_apply j)) l).sub_const _).const_mul _

/-- A tree with fair splits at all depths greater than `L` has no Haar coefficients there. -/
theorem smoothedTree_eq_zero {n : ℕ} (y : TreeData n) {L : ℕ} {u : SplitArray}
    (hu : ∀ l : List Bool, L < l.length → u l = fairSplit)
    (l : List Bool) (hl : L < l.length) : smoothedTree y L u l = 0 := by
  rw [smoothedTree,ite_eq_right (not_le.mpr hl),splitHaar,haarMass,splitMass,splitMass]
  simp only [hu l hl,fairSplit]
  ring

theorem weightedNull_null_of_deep {r : List Bool → ℝ} {x : List Bool → ℝ} (hr : ∀ l, 0 < r l)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ l : List Bool, N ≤ l.length → |x l| ≤ 1/(k+1:ℝ)*r l) : WeightedNull r x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := h k
  refine (shortWords N).finite_toSet.subset fun l hl => ?_
  refine Finset.mem_coe.mpr (mem_shortWords_iff_length_lt.mpr (not_le.mp fun h' => hl ?_))
  change dist (x l/r l) 0 < ε
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (hr l)]
  exact ((div_le_iff₀ (hr l)).mpr (hN l h')).trans_lt hk

theorem ae_eq_fairSplit {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {w : ℕ → I} {L : ℕ}
    (hw : ∀ k, L < k → w k = 0) {n : ℕ} (y : TreeData n) :
    ∀ᵐ u ∂nodePosterior (spikeTree w (dirichletLaw a)) n y, ∀ l : List Bool, L < l.length → u l = fairSplit := by
  refine ae_all_iff.mpr fun l => ?_
  by_cases hl : L < l.length
  · have h₁ : splitUpdate (spikeTree w (dirichletLaw a) l) (routedLabels y l) ≪ spikeTree w (dirichletLaw a) l :=
      absolutelyContinuous_weightedUpdate
        (lintegral_categoricalWeight_mem_Ioo_zero
          (interiorSplits_spikeTree w (dirichlet_interior ha) l) _)
    have h₂ :=
        h₁.ae_le (finiteDepth_spikeTree (D := L+1) (fun k hk => hw k hk) (dirichletLaw a) l hl)
    rw [nodePosterior_apply]
    filter_upwards [(measurePreserving_eval_infinitePi (fun l => splitUpdate (spikeTree w (dirichletLaw a) l)
      (routedLabels y l)) l).quasiMeasurePreserving.ae h₂] with u hu _
    exact hu
  · exact Eventually.of_forall fun u h => absurd h hl

variable {α c C κ : ℝ} {w : ℕ → ℕ → I} {v : ℕ → ℝ} {m L : ℕ → ℕ}

/-- The bridge lies in the weighted sequence space. -/
theorem ae_weightedNull_bridgeHaar (hv : ∀ k, 0 < v k) {a : Bool → ℝ≥0} {P : Measure (ℕ → Bool)}
    (h : ∀ ε > (0:ℝ), ∃ N : ℕ,
      slabUniformLaw a
        {s | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P (normalArray s) l| ≤ ε*v l.length} ≤
      ENNReal.ofReal ε) : ∀ᵐ s ∂slabUniformLaw a,
        WeightedNull (fun l : List Bool => v l.length) (bridgeHaar P (normalArray s)) := by
  have h₁ (k : ℕ) : ∀ᵐ s ∂slabUniformLaw a, ∃ N : ℕ, ∀ l : List Bool, N ≤ l.length →
      |bridgeHaar P (normalArray s) l| ≤ 1/(k+1:ℝ)*v l.length := by
    refine le_antisymm (le_of_forall_gt fun x hx => ?_) zero_le
    obtain ⟨δ,hδ,hδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < x := by
      obtain ⟨q,hq,hq₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
      exact ⟨q,by exact_mod_cast hq,by rwa [ENNReal.ofReal_coe_nnreal]⟩
    obtain ⟨N,hN⟩ := h (min δ (1/(k+1:ℝ))) (lt_min hδ (by positivity))
    refine lt_of_le_of_lt ((measure_fail_mono (Eventually.of_forall fun s hc => ⟨N,fun l hl => (hc l hl).trans ?_⟩)).trans
      (hN.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))) hδ₁
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hv _).le
  filter_upwards [ae_all_iff.mpr h₁] with s hs
  exact weightedNull_null_of_deep (fun l => hv _) hs

theorem projectTest_measurable (S : Finset (List Bool)) : Measurable (projectTest S : (List Bool → ℝ) → List Bool → ℝ) :=
  Measurable.of_eval fun l => measurable_project (X := fun x => x) (fun l => measurable_pi_apply l) S l

/-- The posterior integral of a test of the first levels is an integral over the common source. -/
theorem integral_nodePosterior_eq_integral_slabUniformLaw {n : ℕ} {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i) {w : ℕ → I} {N : ℕ} (hw : ∀ k < N, w k = 1)
    (y : TreeData n) {F : (List Bool → ℝ) → ℝ} (hF : Measurable fun x => F (projectTest (shortWords N) x)) :
    ∫ u, F (projectTest (shortWords N) (treeHaar y u)) ∂nodePosterior (spikeTree w (dirichletLaw a)) n y =
      ∫ s, F (projectTest (shortWords N) (treeHaar y (coupledSplits y s))) ∂slabUniformLaw a := by
  let T : (List Bool → ℝ) → List Bool → ℝ := projectTest (shortWords N)
  have hT : Measurable T := projectTest_measurable _
  have g₁ : Measurable fun u => treeHaar y u := Measurable.of_eval (measurable_treeHaar y)
  have g₂ : Measurable fun s => treeHaar y (coupledSplits y s) := g₁.comp ((measurable_coupledSplits n).comp measurable_prodMk_left)
  have h : (nodePosterior (spikeTree w (dirichletLaw a)) n y).map (fun u => T (treeHaar y u)) =
      (slabUniformLaw a).map fun s => T (treeHaar y (coupledSplits y s)) := by
    ext A hA
    have i₁ : Measurable fun u => T (treeHaar y u) := hT.comp g₁
    have i₂ : Measurable fun s => T (treeHaar y (coupledSplits y s)) := hT.comp g₂
    rw [Measure.map_apply i₁ hA,Measure.map_apply i₂ hA]
    refine measure_nodePosterior_eq ha hw y (hT hA) fun x z hx => ?_
    have e : T x = T z := by
      funext l
      by_cases hl : l ∈ (shortWords N : Set (List Bool))
      · simp only [T,projectTest,indicator_of_mem hl]
        exact hx l (mem_shortWords_iff_length_lt.mp (Finset.mem_coe.mp hl))
      · simp only [T,projectTest,indicator_of_notMem hl]
    change T x ∈ A ↔ T z ∈ A
    rw [e]
  have e (x : List Bool → ℝ) : T (T x) = T x := by
    funext l
    by_cases hl : l ∈ (shortWords N : Set (List Bool))
    · simp only [T,projectTest,indicator_of_mem hl]
    · simp only [T,projectTest,indicator_of_notMem hl]
  have i₁ : Measurable fun u => T (treeHaar y u) := hT.comp g₁
  have i₂ : Measurable fun s => T (treeHaar y (coupledSplits y s)) := hT.comp g₂
  have h₁ : ∫ x, F (T x) ∂(nodePosterior (spikeTree w (dirichletLaw a)) n y).map (fun u => T (treeHaar y u)) =
      ∫ x, F (T x) ∂(slabUniformLaw a).map fun s => T (treeHaar y (coupledSplits y s)) := by rw [h]
  rw [integral_map i₁.aemeasurable hF.aestronglyMeasurable,integral_map i₂.aemeasurable hF.aestronglyMeasurable] at h₁
  exact (integral_congr_ae (Eventually.of_forall fun u => (congrArg F (e (treeHaar y u))).symm)).trans (h₁.trans
    (integral_congr_ae (Eventually.of_forall fun s => congrArg F (e (treeHaar y (coupledSplits y s))))))

theorem gap_measurable {n : ℕ} (κ : Kernel (TreeData n) SplitArray) [IsSFiniteKernel κ] (r : ℕ → ℝ) (N L : ℕ) :
    Measurable fun y : TreeData n => κ y {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L → |treeHaar y u l| ≤ r l.length} := by
  let S : Set (TreeData n × SplitArray) := {q | ∀ l : List Bool, N ≤ l.length → l.length ≤ L → |treeHaar q.1 q.2 l| ≤ r l.length}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_treePair measurable_fst measurable_snd l).norm measurable_const
  exact Kernel.measurable_kernel_prodMk_left hS.compl

/-- With small probabilities of large errors, no test separates the posterior from the bridge. -/
theorem not_weightedSeparated_nodePosterior {n : ℕ} {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {w : ℕ → I}
    {L N : ℕ} (hN : ∀ k < N, w k = 1)
    (hNL : N ≤ L) (hw : ∀ k, L < k → w k = 0) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) {P : Measure (ℕ → Bool)} (y : TreeData n)
    (hP : ∀ᵐ s ∂slabUniformLaw a,
      WeightedNull (fun l : List Bool => v l.length) (bridgeHaar P (normalArray s))) {η : ℝ}
        (hη : 0 < η)
    (h₁ : nodePosterior (spikeTree w (dirichletLaw a)) n y {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L →
      |treeHaar y u l| ≤ η*v l.length} ≤ ENNReal.ofReal η)
    (h₂ : slabUniformLaw a (closeSet P (fun l => η*v l.length) N y)ᶜ ≤ ENNReal.ofReal η)
    (h₃ : slabUniformLaw a
      {s | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P (normalArray s) l| ≤ η*v l.length} ≤
        ENNReal.ofReal η) :
    ¬WeightedSeparated (fun l : List Bool => v l.length) (9*η) (nodePosterior (spikeTree w (dirichletLaw a)) n y)
      (smoothedTree y L) (slabUniformLaw a) fun s => bridgeHaar P (normalArray s) := by
  rintro ⟨F,hF,hs⟩
  let Q := nodePosterior (spikeTree w (dirichletLaw a)) n y
  let r := fun l : List Bool => v l.length
  have hr (l : List Bool) : 0 < r l := hv _
  let T : (List Bool → ℝ) → List Bool → ℝ := projectTest (shortWords N)
  have hb (l : List Bool) : Measurable fun s => bridgeHaar P (normalArray s) l := (measurable_bridgeHaar P l).comp measurable_normalArray
  have hc : Measurable (coupledSplits y) := (measurable_coupledSplits n).comp measurable_prodMk_left
  have hm (l : List Bool) : Measurable fun s => treeHaar y (coupledSplits y s) l := (measurable_treeHaar y l).comp hc
  have hf := ae_eq_fairSplit ha hw y
  have hX : ∀ᵐ u ∂Q, WeightedNull r (smoothedTree y L u) := by
    filter_upwards [hf] with u hu
    refine weightedNull_null_of_deep hr fun k => ⟨L+1,fun l hl => ?_⟩
    rw [smoothedTree_eq_zero y hu l hl,abs_zero]
    exact mul_nonneg (by positivity) (hr l).le
  have g₁ :=
      WeightedTest.compare_le hF hr (measurable_smoothedTree y L)
        (measurable_project (measurable_smoothedTree y L) (shortWords N)) hX
    (Eventually.of_forall fun u => weightedNull_projectTest _ _ _) hη ((measure_fail_mono (by
      filter_upwards [hf] with u hu h
      refine abs_sub_projectTest_le hη.le hr fun l hl => ?_
      by_cases hl' : l.length ≤ L
      · rw [smoothedTree_eq y u hl']
        exact h l hl hl'
      · rw [smoothedTree_eq_zero y hu l (not_le.mp hl'),abs_zero]
        exact mul_nonneg hη.le (hr l).le)).trans h₁)
  have g₂ :=
      WeightedTest.compare_le hF (Q := slabUniformLaw a) hr (measurable_project hm (shortWords N))
        (measurable_project hb (shortWords N))
    (Eventually.of_forall fun u => weightedNull_projectTest _ _ _)
      (Eventually.of_forall fun u => weightedNull_projectTest _ _ _) hη
    ((measure_fail_mono (Eventually.of_forall fun s h l => by
      by_cases hl : l ∈ (shortWords N : Set (List Bool))
      · simp only [projectTest,indicator_of_mem hl]
        exact h l (mem_shortWords_iff_length_lt.mp (Finset.mem_coe.mp hl))
      · simp only [projectTest,indicator_of_notMem hl,sub_self,abs_zero]
        exact mul_nonneg hη.le (hr l).le)).trans h₂)
  have g₃ := WeightedTest.compare_le hF hr hb (measurable_project hb (shortWords N)) hP
    (Eventually.of_forall fun u => weightedNull_projectTest _ _ _) hη
    ((measure_fail_mono (Eventually.of_forall fun s h => abs_sub_projectTest_le hη.le hr h)).trans
      h₃)
  have g₄ :=
      integral_nodePosterior_eq_integral_slabUniformLaw ha hN y
        (hF.continuous_project hr (shortWords N)).measurable
  have g₅ (u : SplitArray) : projectTest (shortWords N) (smoothedTree y L u) = projectTest (shortWords N) (treeHaar y u) := by
    funext l
    by_cases hl : l ∈ (shortWords N : Set (List Bool))
    · simp only [projectTest,indicator_of_mem hl]
      exact smoothedTree_eq y u
          ((mem_shortWords_iff_length_lt.mp (Finset.mem_coe.mp hl)).le.trans hNL)
    · simp only [projectTest,indicator_of_notMem hl]
  simp only [g₅] at g₁
  rw [g₄] at g₁
  rw [abs_sub_comm] at g₃
  have g₆ :=
      abs_sub_le (∫ u, F (smoothedTree y L u) ∂Q)
        (∫ s, F (projectTest (shortWords N) (treeHaar y (coupledSplits y s))) ∂slabUniformLaw a)
    (∫ s, F (bridgeHaar P (normalArray s)) ∂slabUniformLaw a)
  have g₇ :=
      abs_sub_le
        (∫ s, F (projectTest (shortWords N) (treeHaar y (coupledSplits y s))) ∂slabUniformLaw a)
    (∫ s, F (projectTest (shortWords N) (bridgeHaar P (normalArray s))) ∂slabUniformLaw a)
      (∫ s, F (bridgeHaar P (normalArray s)) ∂slabUniformLaw a)
  linarith

/-- The scaled posterior converges weakly to the bridge, uniformly over the class of truths. -/
theorem eventually_spike_bridge_le (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hm₁ : Tendsto m atTop atTop) (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0)
    (hv : GapEnvelope v m L) (hL₁ : Tendsto L atTop atTop) (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      sampleLaw P n {y | WeightedSeparated (fun l : List Bool => v l.length) ε (nodePosterior (spikeTree (w n) (dirichletLaw a)) n y)
        (smoothedTree y (L n)) (slabUniformLaw a) fun s => bridgeHaar P (normalArray s)} ≤
          ENNReal.ofReal ε := by
  let η := ε/9
  have hη : 0 < η := by positivity
  let ζ := min η (η*(ε/2))
  have hζ : 0 < ζ := lt_min hη (by positivity)
  obtain ⟨N₁,hN₁⟩ := exists_eventually_tree_gap_le hα hc hC ha hκ₀ ht hκ hw hm hv hL hζ
  have hb (ε : ℝ) (hε : 0 < ε) :=
      exists_measure_slabUniformLaw_le hα hc hC ha hκ₀ ht hκ hw hm hm₁ hv hL₁ hL hε
  obtain ⟨N₂,hN₂⟩ := hb η hη
  let N := max N₁ N₂
  filter_upwards
      [hN₁,eventually_close_le hc a (r := fun l => η*v l.length) (fun l => mul_pos hη (hv.pos _)) N
        hζ,
    hm₁.eventually_ge_atTop N,hL₁.eventually_ge_atTop N,hm] with n h₁ h₂ h₃ h₄ hm P _ hP
  let Q := nodePosterior (spikeTree (w n) (dirichletLaw a)) n
  let f := fun y : TreeData n => Q y {u | ¬∀ l : List Bool, N₁ ≤ l.length → l.length ≤ L n → |treeHaar y u l| ≤ ζ*v l.length}
  let g := fun y : TreeData n => slabUniformLaw a (closeSet P (fun l => η*v l.length) N y)ᶜ
  have markov {f : TreeData n → ℝ≥0∞} (hf : Measurable f) (h : ∫⁻ y, f y ∂sampleLaw P n ≤ ENNReal.ofReal ζ) :
      sampleLaw P n {y | ENNReal.ofReal η ≤ f y} ≤ ENNReal.ofReal (ε/2) := by
    refine (meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (h.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans_eq (mul_comm _ _))
  refine (measure_mono (t := {y | ENNReal.ofReal η ≤ f y} ∪ {y | ENNReal.ofReal η ≤ g y}) fun y hy => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (markov (gap_measurable Q (fun k => ζ*v k) N₁ (L n)) (h₁ P hP))
      (markov (measurable_measure_slabUniformLaw_compl_closeSet P _ N a)
        (h₂ P fun j => (hP j).1.1))).trans_eq ?_))
  · by_contra h
    rw [Set.mem_union,not_or] at h
    have e : ε = 9*η := by simp only [η]; ring
    have hy' :
        WeightedSeparated (fun l : List Bool => v l.length) ε (Q y) (smoothedTree y (L n))
          (slabUniformLaw a)
      fun s => bridgeHaar P (normalArray s) := hy
    rw [e] at hy'
    refine not_weightedSeparated_nodePosterior ha (N := N) (fun k hk => hm k (hk.le.trans h₃)) h₄
        (hw₁ n) hv.pos y
      (ae_weightedNull_bridgeHaar hv.pos fun ε hε => ⟨_,(hb ε hε).choose_spec P hP⟩) hη ?_
        (not_le.mp h.2).le ?_ hy'
    · refine (measure_fail_mono (Eventually.of_forall fun u hc l hl hl' => ?_)).trans (not_le.mp h.1).le
      exact (hc l ((le_max_left _ _).trans hl) hl').trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hv.pos _).le)
    · exact (measure_fail_mono (Eventually.of_forall fun s hc l hl => hc l ((le_max_right _ _).trans hl))).trans (hN₂ P hP)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end NonparametricBayes
