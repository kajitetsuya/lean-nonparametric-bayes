/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeBridge
public import NonparametricBayes.PolyaTree.ChangingLimit
public import NonparametricBayes.PolyaTree.NormLaws
public import NonparametricBayes.PolyaTree.DyadicIntegral

/-! # The norm of the Gaussian bridge, uniformly over a class of truths
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, p. 15 of the PDF. The class of dyadic masses is compact. Along sequences of truths whose masses converge, the laws of the weighted norms of the bridge and of the sampling error converge weakly to the law of the norm of the limiting bridge. The source cites earlier work for coverage in this norm. The argument with sequences of truths and compactness is ours. Its uniform consequences are in `BridgeNormLaw`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open FractionalPosterior

attribute [local instance] isProbabilityMeasure_normalRows

/-- Every sequence of truths has a subsequence whose cell masses converge to those of a truth in the class. -/
theorem exists_class_compact {α c C : ℝ} (hc : 0 < c) {P : ℕ → Measure (ℕ → Bool)}
    (hP : ∀ n, IsProbabilityMeasure (P n))
    (h : ∀ n, RegularPathTruth (P n) α c C) :
    ∃ Q : Measure (ℕ → Bool), IsProbabilityMeasure Q ∧ RegularPathTruth Q α c C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ l, Tendsto (fun n => binaryMass (P (φ n)) l) atTop (𝓝 (binaryMass Q l)) := by
  have hp₀ (n : ℕ) : (fun j => binaryMass (P n) j) ∈ Set.pi univ fun _ : List Bool => Icc (0:ℝ) 1 := fun j _ =>
    ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_univ_pi fun _ : List Bool => isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq hp₀
  have hl (l : List Bool) : Tendsto (fun n => binaryMass (P (φ n)) l) atTop (𝓝 (p l)) := tendsto_pi_nhds.mp hp l
  have h₁ (l : List Bool) : p l*2^l.length ∈ Icc c C :=
    isClosed_Icc.mem_of_tendsto ((hl l).mul_const _) (Eventually.of_forall fun n => (h (φ n) l).1)
  have h₂ (l : List Bool) : 0 < p l := pos_of_mul_pos_left (hc.trans_le (h₁ l).1) (by positivity)
  have h₀ : p [] = 1 :=
      tendsto_nhds_unique (hl [])
        (tendsto_const_nhds.congr fun n => ((binaryFlow_binaryMass (P (φ n))).1).symm)
  have h₃ (l : List Bool) : p (false::l)+p (true::l) = p l :=
    tendsto_nhds_unique ((hl _).add (hl _)) ((hl l).congr fun n => (binaryMass_add (P (φ n)) l).symm)
  obtain ⟨Q,hQ,hQ₁⟩ := exists_law h₀ h₂ h₃
  refine ⟨Q,hQ,fun l => ⟨by rw [hQ₁]; exact h₁ l,?_⟩,φ,hφ,fun l => by rw [hQ₁]; exact hl l⟩
  have h₄ : Tendsto (fun n => binaryTransition (P (φ n)) l) atTop (𝓝 (binaryTransition Q l)) := by
    unfold binaryTransition
    rw [hQ₁,hQ₁]
    exact (hl _).div (hl _) (h₂ l).ne'
  exact le_of_tendsto (h₄.sub_const _).abs (Eventually.of_forall fun n => (h (φ n) l).2)

/-- The cell mass at `l` as a sum over depth `N`. -/
def levelSum (N : ℕ) (x : binaryLevel N → ℝ) (l : List Bool) : ℝ := ∑ j : binaryLevel N, if l <:+ (j : List Bool) then x j else 0

theorem levelSum_eq {q : List Bool → ℝ} (hq : ∀ l, q (false::l)+q (true::l) = q l) (N : ℕ) (l : List Bool) (hl : l.length ≤ N) :
    levelSum N (fun j => q j) l = q l := by
  have e (N : ℕ) : levelSum N (fun j => q j) l = ∑ j ∈ binaryLevel N, if l <:+ j then q j else 0 :=
    Finset.sum_coe_sort (binaryLevel N) fun j => if l <:+ j then q j else 0
  rw [e]
  induction N, hl using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_single_of_mem l (mem_binaryLevel_iff_length_eq.mpr rfl)]
    · exact ite_eq_left (List.suffix_refl l)
    · intro j hj hn
      exact ite_eq_right fun h => hn
          (h.eq_of_length (mem_binaryLevel_iff_length_eq.mp hj).symm).symm
  | succ N hN ih =>
    rw [sum_binaryLevel_succ,← ih]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h (b : Bool) : l <:+ b::j ↔ l <:+ j := by
      rw [List.suffix_cons_iff]
      refine or_iff_right fun h' => ?_
      have h₁ := congrArg List.length h'
      rw [List.length_cons,mem_binaryLevel_iff_length_eq.mp hj] at h₁
      omega
    simp only [h]
    split
    · exact hq j
    · exact add_zero 0

theorem bddAbove_range_abs_projectTest_div {r : List Bool → ℝ} (hr : ∀ l, 0 < r l)
    (s : Finset (List Bool)) (x : List Bool → ℝ) :
    BddAbove (range fun l => |projectTest s x l|/r l) :=
      (weightedNull_projectTest r s x).bddAbove_range_abs_div hr

theorem class_projection_continuous {r : List Bool → ℝ} (hr : ∀ l, 0 < r l) (s : Finset (List Bool)) :
    Continuous fun x : List Bool → ℝ => weightedNorm r (projectTest s x) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, dist (y i) (x i) < ε/2*r i := by
    rw [eventually_all_finset]
    exact fun i _ => Metric.tendsto_nhds.mp (show Tendsto (fun y : List Bool → ℝ => y i) (𝓝 x) (𝓝 (x i)) from
      (continuous_apply i).tendsto x) _ (mul_pos (half_pos hε) (hr i))
  filter_upwards [h] with y hy
  rw [Real.dist_eq]
  refine (weightedNorm_close_le hr (bddAbove_range_abs_projectTest_div hr s y)
      (bddAbove_range_abs_projectTest_div hr s x) (ε := ε/2) fun i => ?_).trans_lt (half_lt_self hε)
  by_cases hi : i ∈ (s : Set (List Bool))
  · simp only [projectTest,indicator_of_mem hi]
    exact (hy i hi).le
  · simp only [projectTest,indicator_of_notMem hi,sub_self,abs_zero]
    exact mul_nonneg (half_pos hε).le (hr i).le

/-- The norm of the first levels as a function of the cell masses at one depth. -/
def levelNorm (r : List Bool → ℝ) (N : ℕ) (x : binaryLevel N → ℝ) : ℝ :=
  weightedNorm r (projectTest (shortWords N) (haarMass (levelSum N x)))

theorem levelNorm_continuous {r : List Bool → ℝ} (hr : ∀ l, 0 < r l) (N : ℕ) : Continuous (levelNorm r N) := by
  have hs (l : List Bool) : Continuous fun x => levelSum N x l := by
    refine continuous_finsetSum _ fun j _ => ?_
    split
    · exact continuous_apply j
    · exact continuous_const
  have hh : Continuous fun x : binaryLevel N → ℝ => haarMass (levelSum N x) := by
    refine continuous_pi fun l => ?_
    unfold haarMass
    exact ((hs _).sub (hs _)).const_mul _
  exact (class_projection_continuous hr (shortWords N)).comp hh

theorem levelNorm_eq {r : List Bool → ℝ} {q : List Bool → ℝ} (hq : ∀ l, q (false::l)+q (true::l) = q l) (N : ℕ) :
    levelNorm r N (fun j => q j) = weightedNorm r (projectTest (shortWords N) (haarMass q)) := by
  have e : projectTest (shortWords N) (haarMass (levelSum N fun j => q j)) = projectTest (shortWords N) (haarMass q) := by
    funext l
    by_cases hl : l ∈ (shortWords N : Set (List Bool))
    · have h := mem_shortWords_iff_length_lt.mp (Finset.mem_coe.mp hl)
      simp only [projectTest,indicator_of_mem hl,haarMass]
      rw [levelSum_eq hq N (false::l) (Nat.succ_le_of_lt h),levelSum_eq hq N (true::l) (Nat.succ_le_of_lt h)]
    · simp only [projectTest,indicator_of_notMem hl]
  unfold levelNorm
  rw [e]

/-- Scaled errors of the empirical Haar coefficients. The coefficients beyond depth `L` are estimated by zero. -/
def sampleHaar (P : Measure (ℕ → Bool)) {n : ℕ} (y : TreeData n) (L : ℕ) (l : List Bool) : ℝ :=
  √n*((if l.length ≤ L then empiricalHaar y l else 0)-haarMass (binaryMass P) l)

theorem measurable_sampleHaar (P : Measure (ℕ → Bool)) {n : ℕ} (L : ℕ) (l : List Bool) :
    Measurable fun y : TreeData n => sampleHaar P y L l := by
  unfold sampleHaar
  split
  · exact ((measurable_empirical l).sub_const _).const_mul _
  · exact measurable_const

theorem massError_add (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] {n : ℕ} (y : TreeData n) (l : List Bool) :
    massError P y (false::l)+massError P y (true::l) = massError P y l := by
  rw [massError,massError,massError,← visits_add y l,← binaryMass_add P l]
  ring

theorem sampleHaar_eq_haarMass (P : Measure (ℕ → Bool)) {n : ℕ} (y : TreeData n) {L : ℕ}
    {l : List Bool} (hl : l.length ≤ L) :
    sampleHaar P y L l = haarMass (massError P y) l := by
  rw [sampleHaar,ite_eq_left hl,empiricalHaar,haarMass,haarMass,haarMass,massError,massError]
  ring

/-- The tails of the bridge are uniformly small over the class. -/
def BridgeGaps (v : ℕ → ℝ) (α c C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
    normalRows (List Bool) {z | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P z l| ≤ ε*v l.length} ≤ ENNReal.ofReal ε

/-- The tails of the sampling error are uniformly small over the class. -/
def SampleGaps (v : ℕ → ℝ) (L : ℕ → ℕ) (α c C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
    sampleLaw P n {y | ¬∀ l : List Bool, N ≤ l.length → |sampleHaar P y (L n) l| ≤ ε*v l.length} ≤ ENNReal.ofReal ε

variable {v : ℕ → ℝ} {α c C : ℝ} {L : ℕ → ℕ}

theorem truncated_error_le (hv : ∀ k, 0 < v k) {x : List Bool → ℝ} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ l : List Bool, N ≤ l.length → |x l| ≤ ε*v l.length) :
    |weightedNorm (fun l : List Bool => v l.length) x-
      weightedNorm (fun l : List Bool => v l.length) (projectTest (shortWords N) x)| ≤ ε := by
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  have h₁ := bddAbove_range_abs_projectTest_div hr (shortWords N) x
  have h₂ := abs_sub_projectTest_le hε hr hx
  refine weightedNorm_close_le hr ?_ h₁ h₂
  obtain ⟨B,hB⟩ := h₁
  refine ⟨B+ε,?_⟩
  rintro _ ⟨l,rfl⟩
  have h₃ := (div_le_iff₀ (hr l)).mp (hB ⟨l,rfl⟩)
  refine (div_le_iff₀ (hr l)).mpr ?_
  have h₄ := abs_sub_abs_le_abs_sub (x l) (projectTest (shortWords N) x l)
  linarith [h₂ l]

theorem measurable_bridgeNorm (P : Measure (ℕ → Bool)) :
    Measurable fun z => weightedNorm (fun l : List Bool => v l.length) (bridgeHaar P z) :=
  measurable_weightedNorm (measurable_bridgeHaar P)

theorem measurable_sampleNorm (P : Measure (ℕ → Bool)) (n k : ℕ) :
    Measurable fun y : TreeData n => weightedNorm (fun l : List Bool => v l.length) (sampleHaar P y k) :=
  measurable_weightedNorm (measurable_sampleHaar P k)

theorem measurable_projected {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → List Bool → ℝ} (hY : ∀ l, Measurable fun ω => Y ω l)
    (s : Finset (List Bool)) (r : List Bool → ℝ) : Measurable fun ω => weightedNorm r (projectTest s (Y ω)) := by
  refine measurable_weightedNorm fun l => ?_
  by_cases hl : l ∈ (s : Set (List Bool))
  · simp only [projectTest,indicator_of_mem hl]
    exact hY l
  · simp only [projectTest,indicator_of_notMem hl]
    exact measurable_const

/-- The law of the norm of the bridge depends continuously on the truth. -/
theorem tendsto_bridge_norm (hv : ∀ k, 0 < v k) (hc : 0 < c) (hB : BridgeGaps v α c C)
    {P : ℕ → Measure (ℕ → Bool)}
    [∀ n, IsProbabilityMeasure (P n)] {Q : Measure (ℕ → Bool)} [IsProbabilityMeasure Q] (hP : ∀ n, RegularPathTruth (P n) α c C)
    (hQ : RegularPathTruth Q α c C) (h : ∀ l, Tendsto (fun n => binaryMass (P n) l) atTop (𝓝 (binaryMass Q l))) :
    Tendsto (fun n => law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) (P n))) atTop
      (𝓝 (law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) Q))) := by
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  have hq (l : List Bool) : 0 < binaryMass Q l := pos_of_mul_pos_left (hc.trans_le (hQ l).1.1) (by positivity)
  refine tendsto_weak_approximation (S := fun _ => normalRows (List Bool))
      (fun n => measurable_bridgeNorm (P n)) (measurable_bridgeNorm Q)
    fun ε hε => ?_
  obtain ⟨N,hN⟩ := hB ε hε
  have key (R : Measure (ℕ → Bool)) [IsProbabilityMeasure R] (hR : RegularPathTruth R α c C) :
      normalRows (List Bool) {z | ε < |weightedNorm (fun l : List Bool => v l.length) (bridgeHaar R z)-
        weightedNorm (fun l : List Bool => v l.length) (projectTest (shortWords N) (bridgeHaar R z))|} ≤ ENNReal.ofReal ε :=
    (measure_mono fun _ hz => by exact fun hx => (not_le.mpr hz)
                                   (truncated_error_le hv hε.le hx)).trans (hN R hR)
  refine ⟨fun n z => weightedNorm (fun l : List Bool => v l.length) (projectTest (shortWords N) (bridgeHaar (P n) z)),
    fun n => measurable_projected (measurable_bridgeHaar (P n)) _ _,
    fun z => weightedNorm (fun l : List Bool => v l.length) (projectTest (shortWords N) (bridgeHaar Q z)),
    measurable_projected (measurable_bridgeHaar Q) _ _,?_,Eventually.of_forall fun n => key (P n) (hP n),key Q hQ⟩
  exact tendsto_law _ _ fun z => ((class_projection_continuous hr (shortWords N)).tendsto _).comp
    (tendsto_pi_nhds.mpr fun l => tendsto_bridgeHaar hq h z l)

/-- The norm of the sampling error converges in law under changing truths. -/
theorem tendsto_sample_norm (hv : ∀ k, 0 < v k) (hB : BridgeGaps v α c C)
    (hS : SampleGaps v L α c C) (hL : Tendsto L atTop atTop)
    {P : ℕ → Measure (ℕ → Bool)} [∀ n, IsProbabilityMeasure (P n)] {Q : Measure (ℕ → Bool)} [IsProbabilityMeasure Q]
    (hP : ∀ n, RegularPathTruth (P n) α c C) (hQ : RegularPathTruth Q α c C)
    (h : ∀ l, Tendsto (fun n => binaryMass (P n) l) atTop (𝓝 (binaryMass Q l))) :
    Tendsto (fun n => law (sampleLaw (P n) n) (measurable_sampleNorm (v := v) (P n) n (L n))) atTop
      (𝓝 (law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) Q))) := by
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  refine tendsto_weak_approximation (S := fun n => sampleLaw (P n) n)
      (fun n => measurable_sampleNorm (P n) n (L n)) (measurable_bridgeNorm Q)
    fun ε hε => ?_
  obtain ⟨N₁,h₁⟩ := hB ε hε
  obtain ⟨N₂,h₂⟩ := hS ε hε
  let N := max N₁ N₂
  let r := fun l : List Bool => v l.length
  refine ⟨fun n y => weightedNorm r (projectTest (shortWords N) (sampleHaar (P n) y (L n))),
    fun n => measurable_projected (measurable_sampleHaar (P n) (L n)) _ _,
    fun z => weightedNorm r (projectTest (shortWords N) (bridgeHaar Q z)),measurable_projected (measurable_bridgeHaar Q) _ _,?_,?_,?_⟩
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F => ?_
    rw [law_integral F.continuous]
    have h₃ :=
        tendsto_mass h N (F := fun x => F (levelNorm r N x))
          (F.continuous.comp (levelNorm_continuous hr N)) (B := ‖F‖)
      fun x => F.norm_coe_le_norm _
    have e₁ (z : List Bool → Bool → ℝ) : levelNorm r N (fun l => bridgeMass Q z l) =
        weightedNorm r (projectTest (shortWords N) (bridgeHaar Q z)) := levelNorm_eq (bridgeMass_add Q z) N
    simp_rw [e₁] at h₃
    refine h₃.congr' ?_
    filter_upwards [hL.eventually_ge_atTop N] with n hn
    rw [law_integral F.continuous]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg F ?_)
    rw [levelNorm_eq (massError_add (P n) y) N]
    refine congrArg _ (funext fun l => ?_)
    by_cases hl : l ∈ (shortWords N : Set (List Bool))
    · simp only [projectTest,indicator_of_mem hl]
      exact (sampleHaar_eq_haarMass (P n) y
          ((mem_shortWords_iff_length_lt.mp (Finset.mem_coe.mp hl)).le.trans hn)).symm
    · simp only [projectTest,indicator_of_notMem hl]
  · filter_upwards [h₂] with n hn
    exact (hn (P n) (hP n)).trans'
        (measure_mono fun _ hy hx => (not_le.mpr hy) (truncated_error_le hv hε.le fun l hl =>
      hx l ((le_max_right _ _).trans hl)))
  · exact (h₁ Q hQ).trans'
      (measure_mono fun _ hz hx => (not_le.mpr hz) (truncated_error_le hv hε.le fun l hl =>
      hx l ((le_max_left _ _).trans hl)))

end NonparametricBayes
