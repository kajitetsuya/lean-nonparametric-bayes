/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SlabCoupling
public import NonparametricBayes.PolyaTree.InputProduct
public import NonparametricBayes.PolyaTree.TreeGap

/-! # Tails of the Gaussian bridge, uniformly over a class of truths
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. The scaled coefficients of the posterior at the first levels are close to those of the bridge with probability tending to one. The tail bounds for the posterior therefore pass to the bridge, so its covariance is not needed for them.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_slabUniformLaw

/-- Scaled Haar coefficients of a tree, centered at those of the sample. -/
def treeHaar {n : ℕ} (y : TreeData n) (u : SplitArray) (l : List Bool) : ℝ :=
  √n*(splitHaar (fun j => u j false) l-empiricalHaar y l)

theorem empiricalHaar_eq_splitHaar {n : ℕ} (hn : 0 < n) (y : TreeData n) (l : List Bool) :
    empiricalHaar y l = splitHaar (countSplit (nodeCounts y)) l := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have e (j : List Bool) (i : Bool) : (nodeCounts y j i:ℝ) = visits y (i::j) :=
      count_routedLabels_eq_visits y j i
  have h : BinaryFlow (fun j => visits y j/n) (countSplit (nodeCounts y)) := by
    refine ⟨?_,fun j => ?_⟩
    · have h₀ : visits y [] = n := by simp [visits,binaryCell,pathNode]
      simp only [h₀]
      exact div_self hn₀.ne'
    have h₀ := visits_nonneg y (false::j)
    have h₁ := visits_nonneg y (true::j)
    have h₂ := visits_add y j
    simp only [countSplit,e]
    rw [show visits y (false::j)+visits y (true::j) = visits y j by linarith]
    refine ⟨div_nonneg (visits_nonneg y j) hn₀.le,⟨div_nonneg h₀ (visits_nonneg y j),div_le_one_of_le₀ (by linarith) (visits_nonneg y j)⟩,?_⟩
    rcases (visits_nonneg y j).eq_or_lt with h₃ | h₃
    · rw [← h₃,show visits y (false::j) = 0 by linarith,show visits y (true::j) = 0 by linarith]
      simp
    · constructor
      · field_simp
      · rw [show visits y (true::j) = visits y j-visits y (false::j) by linarith]
        field_simp
  rw [splitHaar,haarMass,← h.eq_splitMass,← h.eq_splitMass,empiricalHaar,haarMass]
  ring

theorem measurable_splitHaar {Ω : Type*} [MeasurableSpace Ω] {t : Ω → List Bool → ℝ} (ht : ∀ l, Measurable fun ω => t ω l)
    (l : List Bool) : Measurable fun ω => splitHaar (t ω) l := by
  have h (l : List Bool) : Measurable fun ω => splitMass (t ω) l := by
    induction l with
    | nil => exact measurable_const
    | cons b l ih =>
      cases b
      · exact ih.mul (ht l)
      · exact ih.mul (measurable_const.sub (ht l))
  exact ((h _).sub (h _)).const_mul _

theorem splitHaar_congr {t u : List Bool → ℝ} {N : ℕ} (h : ∀ j : List Bool, j.length < N → t j = u j) (l : List Bool)
    (hl : l.length < N) : splitHaar t l = splitHaar u l := by
  have h₁ (j : List Bool) (hj : j.length ≤ N) : splitMass t j = splitMass u j := by
    induction j with
    | nil => rfl
    | cons b j ih =>
      have hj' : j.length < N := by simpa using hj
      cases b <;> rw [splitMass,splitMass,ih hj'.le,h j hj']
  rw [splitHaar,splitHaar,haarMass,haarMass,h₁ _ (by simpa using hl),h₁ _ (by simpa using hl)]

theorem measurable_treeHaar {n : ℕ} (y : TreeData n) (l : List Bool) : Measurable fun u => treeHaar y u l :=
  ((measurable_splitHaar (fun j => (measurable_pi_apply false).comp (measurable_pi_apply j)) l).sub_const _).const_mul _

/-- The posterior probability of an event of the first levels is a probability under the common source. -/
theorem measure_nodePosterior_eq {n : ℕ} {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {w : ℕ → I} {N : ℕ}
    (hw : ∀ k < N, w k = 1)
    (y : TreeData n) {A : Set (List Bool → ℝ)} (hA : MeasurableSet A)
    (hN : ∀ x z : List Bool → ℝ, (∀ l : List Bool, l.length < N → x l = z l) → (x ∈ A ↔ z ∈ A)) :
    nodePosterior (spikeTree w (dirichletLaw a)) n y {u | treeHaar y u ∈ A} =
      slabUniformLaw a {s | treeHaar y (coupledSplits y s) ∈ A} := by
  let S := {l : List Bool | l.length < N}
  let g : (S → Bool → ℝ) → List Bool → ℝ := fun x =>
    fun l => √n*(splitHaar (fun j => if h : j ∈ S then x ⟨j,h⟩ false else 0) l-empiricalHaar y l)
  have hg : Measurable g := by
    refine Measurable.of_eval fun l => ((measurable_splitHaar (fun j => ?_) l).sub_const _).const_mul _
    by_cases h : j ∈ S
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply false).comp (measurable_pi_apply _)
    · simp only [dite_eq_right h]
      exact measurable_const
  have h₁ (u : SplitArray) : treeHaar y u ∈ A ↔ g (S.domRestrict u) ∈ A := by
    refine hN _ _ fun l hl => ?_
    simp only [treeHaar,g]
    rw [splitHaar_congr (N := N) (fun j hj => ?_) l hl]
    rw [dite_eq_left (show j ∈ S from hj)]
    rfl
  have h₂ := congrArg (fun μ => μ (g ⁻¹' A)) (first_levels_eq ha hw y)
  have hr : Measurable (S.domRestrict : SplitArray → _) := by fun_prop
  have hs : Measurable (coupledSplits y) := (measurable_coupledSplits n).comp measurable_prodMk_left
  simp only at h₂
  rw [Measure.map_apply hr (hg hA),Measure.map_apply hr (hg hA),Measure.map_apply hs (hr (hg hA))] at h₂
  simp only [h₁]
  exact h₂

/-- The sources for which the posterior is close to the bridge at the first levels. -/
def closeSet {n : ℕ} (P : Measure (ℕ → Bool)) (r : List Bool → ℝ) (N : ℕ) (y : TreeData n) :
    Set SplitInput :=
  {s | ∀ l : List Bool, l.length < N → |treeHaar y (coupledSplits y s) l-bridgeHaar P (normalArray s) l| ≤ r l}

theorem measurableSet_closeSet {n : ℕ} (P : Measure (ℕ → Bool)) (r : List Bool → ℝ) (N : ℕ)
    (y : TreeData n) :
    MeasurableSet (closeSet P r N y) := by
  have hs : Measurable (coupledSplits y) := (measurable_coupledSplits n).comp measurable_prodMk_left
  have hb (l : List Bool) : Measurable fun s => bridgeHaar P (normalArray s) l := by
    exact (measurable_bridgeHaar P l).comp measurable_normalArray
  simp only [closeSet,ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_le (((measurable_treeHaar y l).comp hs).sub (hb l)).norm measurable_const

theorem measurable_empirical {n : ℕ} (l : List Bool) : Measurable fun y : TreeData n => empiricalHaar y l := by
  have h (j : List Bool) : Measurable fun y : TreeData n => visits y j := event_count_measurable (measurableSet_binaryCell j)
  exact (((h _).sub (h _)).const_mul _).div_const _

theorem measurable_treePair {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {f : Ω → TreeData n} {g : Ω → SplitArray}
    (hf : Measurable f) (hg : Measurable g) (l : List Bool) : Measurable fun ω => treeHaar (f ω) (g ω) l := by
  exact ((measurable_splitHaar (fun j => (measurable_pi_apply false).comp ((measurable_pi_apply j).comp hg)) l).sub
    ((measurable_empirical l).comp hf)).const_mul _

theorem measurable_measure_slabUniformLaw_compl_closeSet {n : ℕ} (P : Measure (ℕ → Bool))
    (r : List Bool → ℝ) (N : ℕ) (a : Bool → ℝ≥0) :
    Measurable fun y : TreeData n => slabUniformLaw a (closeSet P r N y)ᶜ := by
  have hb (l : List Bool) : Measurable fun s => bridgeHaar P (normalArray s) l :=
    (measurable_bridgeHaar P l).comp measurable_normalArray
  let S : Set (TreeData n × SplitInput) := {q | ∀ l : List Bool, l.length < N →
    |treeHaar q.1 (coupledSplits q.1 q.2) l-bridgeHaar P (normalArray q.2) l| ≤ r l}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurableSet_le
      ((measurable_treePair measurable_fst (measurable_coupledSplits n) l).sub ((hb l).comp measurable_snd)).norm measurable_const
  exact measurable_measure_prodMk_left hS.compl

/-- The posterior is close to the bridge at the first levels with probability tending to one, uniformly over the laws with cell masses bounded below. -/
theorem eventually_close_le {c : ℝ} (hc : 0 < c) (a : Bool → ℝ≥0) {r : List Bool → ℝ}
    (hr : ∀ l, 0 < r l) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P],
      (∀ j, c ≤ binaryMass P j*2^j.length) →
        ∫⁻ y, slabUniformLaw a (closeSet P r N y)ᶜ ∂sampleLaw P n ≤ ENNReal.ofReal ε := by
  let A : ℕ → Set SplitInput :=
      fun M => {s | ∀ n ≥ M, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P],
    (∀ j, c ≤ binaryMass P j*2^j.length) → ∀ k : List Bool → Bool → ℕ,
      (∀ j : List Bool, j.length ≤ N → ∀ i, |(k j i:ℝ)/n-binaryMass P (i::j)| ≤ 1/(M+1:ℝ)) → ∀ l : List Bool, l.length < N →
        |√n*(splitHaar (coupledSplit k s) l-splitHaar (countSplit k) l)-bridgeHaar P (normalArray s)
          l| ≤ r l}
  have hA : Monotone A := by
    intro i j hij s hs n hn P _ hP k hk
    refine hs n (hij.trans hn) P hP k fun l hl b => (hk l hl b).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hA₁ : ∀ᵐ s ∂slabUniformLaw a, s ∈ ⋃ M, A M := by
    filter_upwards [ae_goodInput_slabUniformLaw a] with s hs
    choose f hf using fun l => exists_uniform_splits_le hc hs l (hr l)
    let T := (Finset.range N).biUnion binaryLevel
    have hT (l : List Bool) (hl : l.length < N) : f l ≤ T.sup f :=
      Finset.le_sup
        (Finset.mem_biUnion.mpr
          ⟨l.length,Finset.mem_range.mpr hl,mem_binaryLevel_iff_length_eq.mpr rfl⟩)
    refine mem_iUnion.mpr ⟨T.sup f,fun n hn P _ hP k hk l hl => ?_⟩
    refine hf l n ((hT l hl).trans hn) P hP k fun j hj b => (hk j (hj.trans hl.le) b).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hT l hl))
  have hA₂ : Tendsto (fun M => slabUniformLaw a (A M)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := slabUniformLaw a) hA
    have h₁ : slabUniformLaw a (⋃ M, A M) = 1 :=
        (measure_congr (eventuallyEqSet_univ.mpr hA₁)).trans measure_univ
    rwa [h₁] at h
  obtain ⟨M,hM⟩ := (hA₂.eventually (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'))).exists
  obtain ⟨e,he,he₁⟩ := exists_counts_close N (δ := 1/(M+1:ℝ)) (by positivity)
  filter_upwards [he₁,he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))),eventually_ge_atTop (max M 1)]
    with n h₁ h₂ h₃ P _ hP
  have hn : 0 < n := (le_max_right _ _).trans h₃
  let B := {y : TreeData n | ¬∀ j : List Bool, j.length ≤ N → ∀ i, |(nodeCounts y j i:ℝ)/n-binaryMass P (i::j)| ≤ 1/(M+1:ℝ)}
  have h₄ (y : TreeData n) (hy : y ∉ B) : slabUniformLaw a (closeSet P r N y)ᶜ ≤
      ENNReal.ofReal (ε/2) := by
    have h₅ : A M ⊆ closeSet P r N y := by
      intro s hs l hl
      rw [treeHaar,empiricalHaar_eq_splitHaar hn]
      exact hs n ((le_max_left _ _).trans h₃) P hP (nodeCounts y) (not_not.mp hy) l hl
    rw [prob_compl_eq_one_sub (measurableSet_closeSet P r N y)]
    refine tsub_le_iff_left.mpr ?_
    have h₆ := hM.le.trans (measure_mono h₅)
    exact tsub_le_iff_right.mp h₆
  calc _ ≤ ∫⁻ y, B.indicator 1 y+ENNReal.ofReal (ε/2) ∂sampleLaw P n := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]
          exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hy,zero_add]
          exact h₄ y hy
    _ = ∫⁻ y, B.indicator 1 y ∂sampleLaw P n+ENNReal.ofReal (ε/2) := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) :=
        add_le_add_left (((lintegral_indicator_one_le _).trans (h₁ P)).trans h₂.le) _
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

theorem kernel_average_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y)
    (μ : Measure X) (S : Set Y) :
    ∫⁻ x, κ x S ∂μ ≤ (κ ∘ₘ μ) S := by
  rw [← measure_toMeasurable S,Measure.bind_apply (measurableSet_toMeasurable _ _) κ.aemeasurable]
  exact lintegral_mono fun x => measure_mono (subset_toMeasurable _ _)

variable {α c C κ : ℝ} {w : ℕ → ℕ → I} {v : ℕ → ℝ} {m L : ℕ → ℕ}

/-- The posterior coefficients centered at those of the sample are negligible at deep levels, uniformly over the class. -/
theorem exists_eventually_tree_gap_le (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hv : GapEnvelope v m L)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      ∫⁻ y, nodePosterior (spikeTree (w n) (dirichletLaw a)) n y {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L n →
        |treeHaar y u l| ≤ ε*v l.length} ∂sampleLaw P n ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁,h₁⟩ := exists_eventually_posterior_gap_le hα hc hC ha hκ₀ ht hκ hw hm hv (half_pos hε)
  obtain ⟨N₂,h₂⟩ := exists_eventually_empirical_gap_le (α := α) (c := c) hC hv hL (half_pos hε)
  refine ⟨max N₁ N₂,?_⟩
  filter_upwards [h₁,h₂] with n h₁ h₂ P _ hP
  let S := {u : SplitArray | ¬∀ l : List Bool, N₁ ≤ l.length → l.length ≤ L n →
    √n*|haarMass (binaryMass (dirichletTree Bool u)) l-haarMass (binaryMass P) l| ≤ ε/2*v l.length}
  let B := {y : TreeData n | ¬∀ l : List Bool, N₂ ≤ l.length → l.length ≤ L n →
    √n*|empiricalHaar y l-haarMass (binaryMass P) l| ≤ ε/2*v l.length}
  have h₃ (y : TreeData n) : nodePosterior (spikeTree (w n) (dirichletLaw a)) n y
      {u | ¬∀ l : List Bool, max N₁ N₂ ≤ l.length → l.length ≤ L n → |treeHaar y u l| ≤ ε*v l.length} ≤
        nodePosterior (spikeTree (w n) (dirichletLaw a)) n y S+B.indicator 1 y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact prob_le_one.trans le_add_self
    rw [indicator_of_notMem hy,add_zero]
    have h₄ :=
        posterior_interior (interiorSplits_spikeTree (w n) (dirichlet_interior ha))
          (Measure.dirac y)
    rw [Measure.dirac_bind (Kernel.measurable _)] at h₄
    refine measure_mono_ae ?_
    filter_upwards [h₄] with u hu hb hs
    refine hb fun l hl hl' => ?_
    have h₅ := hs l ((le_max_left _ _).trans hl) hl'
    have h₆ := not_not.mp hy l ((le_max_right _ _).trans hl) hl'
    have h₇ : splitHaar (fun j => u j false) l = haarMass (binaryMass (dirichletTree Bool u)) l := by
      rw [splitHaar,haarMass,haarMass,(binaryFlow_tree hu).eq_splitMass,
          (binaryFlow_tree hu).eq_splitMass]
    rw [treeHaar,h₇,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have h₈ := abs_sub_le (haarMass (binaryMass (dirichletTree Bool u)) l) (haarMass (binaryMass P) l) (empiricalHaar y l)
    rw [abs_sub_comm (haarMass (binaryMass P) l)] at h₈
    have h₉ := mul_le_mul_of_nonneg_left h₈ (sqrt_nonneg (n:ℝ))
    linarith
  refine (lintegral_mono h₃).trans ?_
  have hB : MeasurableSet B := by
    have h : MeasurableSet Bᶜ := by
      have e : Bᶜ = ⋂ l : List Bool, ⋂ _ : N₂ ≤ l.length, ⋂ _ : l.length ≤ L n,
          {y : TreeData n | √n*|empiricalHaar y l-haarMass (binaryMass P) l| ≤ ε/2*v l.length} := by
        ext y
        simp only [mem_iInter]
        exact not_not
      rw [e]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (((measurable_empirical l).sub_const _).norm.const_mul _) measurable_const
    exact h.of_compl
  rw [lintegral_add_right _ (measurable_one.indicator hB)]
  refine (add_le_add ((kernel_average_le _ _ S).trans (h₁ P hP))
      ((lintegral_indicator_one_le _).trans (h₂ P hP))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- The coefficients of the bridge are negligible at deep levels, uniformly over the class. -/
theorem exists_measure_slabUniformLaw_le (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hm₁ : Tendsto m atTop atTop) (hv : GapEnvelope v m L) (hL₁ : Tendsto L atTop atTop)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      slabUniformLaw a
        {s | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P (normalArray s) l| ≤ ε*v l.length} ≤
        ENNReal.ofReal ε := by
  obtain ⟨N,hN⟩ := exists_eventually_tree_gap_le hα hc hC ha hκ₀ ht hκ hw hm hv hL (half_pos hε)
  refine ⟨N,fun P _ hP => ?_⟩
  let E := fun M =>
      {s : SplitInput | ¬∀ l : List Bool, N ≤ l.length → l.length < M →
        |bridgeHaar P (normalArray s) l| ≤ ε*v l.length}
  have hE : {s | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P (normalArray s) l| ≤ ε*v l.length} ⊆ ⋃ M, E M := by
    intro s hs
    push Not at hs
    obtain ⟨l,hl,hl'⟩ := hs
    exact mem_iUnion.mpr ⟨l.length+1,fun h => absurd (h l hl (Nat.lt_succ_self _)) (not_le.mpr hl')⟩
  have hE₁ : Monotone E := fun i j hij s hs h => hs fun l hl hl' => h l hl (hl'.trans_le hij)
  refine (measure_mono hE).trans ?_
  rw [hE₁.measure_iUnion]
  refine iSup_le fun M => ?_
  have h₁ :=
      eventually_close_le hc a (r := fun l => ε/2*v l.length)
        (fun l => mul_pos (half_pos hε) (hv.pos _)) M (half_pos hε)
  obtain ⟨n,⟨h₂,hm⟩,h₃,h₄,h₅⟩ := ((hN.and hm).and (h₁.and ((hm₁.eventually_ge_atTop M).and (hL₁.eventually_ge_atTop M)))).exists
  let A : Set (List Bool → ℝ) := {x | ¬∀ l : List Bool, N ≤ l.length → l.length < M → |x l| ≤ ε/2*v l.length}
  have hA : MeasurableSet A := by
    have h : MeasurableSet Aᶜ := by
      have e : Aᶜ = ⋂ l : List Bool, ⋂ _ : N ≤ l.length, ⋂ _ : l.length < M, {x : List Bool → ℝ | |x l| ≤ ε/2*v l.length} := by
        ext x
        simp only [mem_iInter]
        exact not_not
      rw [e]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply l).norm measurable_const
    exact h.of_compl
  have h₆ (y : TreeData n) : slabUniformLaw a (E M) ≤
      slabUniformLaw a (closeSet P (fun l => ε/2*v l.length) M y)ᶜ+
      nodePosterior (spikeTree (w n) (dirichletLaw a)) n y {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L n →
        |treeHaar y u l| ≤ ε/2*v l.length} := by
    have h₇ :=
        measure_nodePosterior_eq ha (w := w n) (N := M) (fun k hk => hm k (hk.le.trans h₄)) y hA
          fun x z h => by
      refine not_congr (forall_congr' fun l => forall_congr' fun _ => forall_congr' fun hl => ?_)
      rw [h l hl]
    refine (measure_mono (t := (closeSet P (fun l => ε/2*v l.length) M y)ᶜ ∪ {s | treeHaar y (coupledSplits y s) ∈ A}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    · intro s hs
      by_contra h
      rw [Set.mem_union,not_or] at h
      have h₈ := not_not.mp h.1
      have h₉ := not_not.mp h.2
      refine hs fun l hl hl' => ?_
      have i₁ := h₈ l hl'
      have i₂ := h₉ l hl hl'
      have i₃ := abs_sub_abs_le_abs_sub (bridgeHaar P (normalArray s) l) (treeHaar y (coupledSplits y s) l)
      rw [abs_sub_comm] at i₃
      simp only at i₁
      linarith
    · rw [← h₇]
      exact measure_mono fun u hu h => hu fun l hl hl' => h l hl (hl'.le.trans h₅)
  calc slabUniformLaw a (E M) = ∫⁻ _,
         slabUniformLaw a (E M) ∂sampleLaw P n := by rw [lintegral_const,measure_univ,mul_one]
    _ ≤ ∫⁻ y, slabUniformLaw a (closeSet P (fun l => ε/2*v l.length) M y)ᶜ+
        nodePosterior (spikeTree (w n) (dirichletLaw a)) n y {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L n →
          |treeHaar y u l| ≤ ε/2*v l.length} ∂sampleLaw P n := lintegral_mono h₆
    _ ≤ ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) := by
        rw [lintegral_add_left (measurable_measure_slabUniformLaw_compl_closeSet P _ M a)]
        exact add_le_add (h₃ P fun j => (hP j).1.1) (h₂ P hP)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end NonparametricBayes
