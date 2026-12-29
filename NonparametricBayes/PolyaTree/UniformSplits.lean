/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeRate
public import NonparametricBayes.PolyaTree.BridgeFlow

/-! # Uniform Gaussian expansions of split products
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. The posterior splits are functions of the label counts and of a common source. For a fixed source, the scaled Haar coefficients are close to those of a Gaussian bridge whenever the label counts are close to their means. This holds uniformly over all laws with cell masses bounded below, by compactness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- Cell masses as products of splits. No range condition is needed. -/
def splitMass (t : List Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | false::l => splitMass t l*t l
  | true::l => splitMass t l*(1-t l)

theorem BinaryFlow.eq_splitMass {q t : List Bool → ℝ} (h : BinaryFlow q t) (l : List Bool) : q l = splitMass t l := by
  induction l with
  | nil => exact h.1
  | cons b l ih =>
    cases b
    · rw [(h.2 l).2.2.1,ih,splitMass]
    · rw [(h.2 l).2.2.2,ih,splitMass]

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

/-- Expansions of the splits at all shorter words give an expansion of the cell masses. -/
theorem rootExpansion_splitMass {u v : ℕ → List Bool → ℝ} {z : List Bool → Bool → ℝ} {d : ℕ}
    (h : ∀ l : List Bool, l.length < d → RootExpansion (fun n => u n l) (fun n => v n l) (binaryTransition P l) (gaussianSplit P z l))
    (l : List Bool) (hl : l.length ≤ d) :
    RootExpansion (fun n => splitMass (u n) l) (fun n => splitMass (v n) l) (binaryMass P l) (bridgeMass P z l) := by
  induction l with
  | nil =>
    simp_rw [splitMass,(binaryFlow_binaryMass P).1,bridgeMass]
    exact RootExpansion.const _
  | cons i l ih =>
    have hl' : l.length < d := by simpa using hl
    have h₁ := ih hl'.le
    cases i
    · simp_rw [splitMass,((binaryFlow_binaryMass P).2 l).2.2.1,bridgeMass]
      exact h₁.mul (h l hl')
    · simp_rw [splitMass,((binaryFlow_binaryMass P).2 l).2.2.2,bridgeMass]
      have ht := (RootExpansion.const 1).sub (h l hl')
      rw [zero_sub] at ht
      exact h₁.mul ht

/-- The Haar coefficients of a tree with the splits `t`. -/
def splitHaar (t : List Bool → ℝ) : List Bool → ℝ := haarMass (splitMass t)

/-- The splits of the label counts `k`. -/
def countSplit (k : List Bool → Bool → ℕ) (l : List Bool) : ℝ := k l false/(k l false+k l true)

/-- The splits of the posterior with label counts `k` and source `u`. -/
def coupledSplit (k : List Bool → Bool → ℕ) (u : SplitInput) (l : List Bool) : ℝ :=
    coupledNode (k l) (u l) false

theorem tendsto_sqrt_mul_splitHaar (hp : ∀ l, 0 < binaryMass P l) {u : SplitInput}
    (hu : GoodInput u)
    {K : ℕ → List Bool → Bool → ℕ} {l : List Bool}
    (hK : ∀ j : List Bool, j.length ≤ l.length → ∀ i, Tendsto (fun n : ℕ => (K n j i:ℝ)/n) atTop (𝓝 (binaryMass P (i::j)))) :
    Tendsto (fun n : ℕ => √n*(splitHaar (coupledSplit (K n) u) l-splitHaar (countSplit (K n)) l))
      atTop
      (𝓝 (bridgeHaar P (normalArray u) l)) := by
  have h₁ (j : List Bool) (hj : j.length < l.length+1) :
      RootExpansion (fun n => coupledSplit (K n) u j) (fun n => countSplit (K n) j)
      (binaryTransition P j) (gaussianSplit P (normalArray u) j) := by
    have hm : binaryMass P (false::j)+binaryMass P (true::j) = binaryMass P j := by
      obtain ⟨_,_,h₁,h₂⟩ := (binaryFlow_binaryMass P).2 j
      linarith
    have hh :=
        rootExpansion_countDraw_div_countDraw (hp _) (hp _) (hK j (Nat.lt_succ_iff.mp hj) false)
          (hK j (Nat.lt_succ_iff.mp hj) true) 0 0
      (hu j false) (hu j true)
    rw [hm] at hh
    have e₁ (n : ℕ) : coupledSplit (K n) u j = countDraw (K n j false) (u j false)/
        (countDraw (K n j false) (u j false)+countDraw (K n j true) (u j true)) := by
      simp [coupledSplit,coupledNode,proportions,add_comm]
    simp_rw [e₁]
    have e₂ (n : ℕ) : countSplit (K n) j = (((0:ℝ≥0):ℝ)+K n j false)/((((0:ℝ≥0):ℝ)+K n j false)+(((0:ℝ≥0):ℝ)+K n j true)) := by
      simp [countSplit]
    simp_rw [e₂]
    exact hh
  have h₂ := rootExpansion_splitMass h₁
  have h₃ := ((RootExpansion.const ((√2)^l.length)).mul ((h₂ (false::l) (by simp)).sub (h₂ (true::l) (by simp)))).2
  rw [zero_mul,zero_add] at h₃
  exact h₃

theorem extend_limit {φ : ℕ → ℕ} (hφ : StrictMono φ) {f g : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 a)) : Tendsto (Function.extend φ f g) atTop (𝓝 a) := by
  intro U hU
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hf hU)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg hU)
  refine eventually_atTop.mpr ⟨max M (φ J),fun m hm => ?_⟩
  by_cases h : ∃ j, φ j = m
  · obtain ⟨j,rfl⟩ := h
    rw [hφ.injective.extend_apply]
    exact hJ j (hφ.le_iff_le.mp ((le_max_right _ _).trans hm))
  · rw [Function.extend_apply' _ _ _ h]
    exact hM m ((le_max_left _ _).trans hm)

/-- Consistent positive cell masses define a law. -/
theorem exists_law {p : List Bool → ℝ} (h₀ : p [] = 1) (hp : ∀ l, 0 < p l) (hs : ∀ l, p (false::l)+p (true::l) = p l) :
    ∃ P : Measure (ℕ → Bool), IsProbabilityMeasure P ∧ ∀ l, binaryMass P l = p l := by
  let u : SplitArray := fun l b => p (b::l)/p l
  have hu (l : List Bool) : (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1 := by
    refine ⟨fun i => div_pos (hp _) (hp _),?_⟩
    simp only [u,Fintype.sum_bool]
    rw [← add_div,add_comm,hs,div_self (hp l).ne']
  refine ⟨dirichletTree Bool u,inferInstance,fun l => ?_⟩
  have h₁ : BinaryFlow p (fun l => u l false) := by
    refine ⟨h₀,fun l => ⟨(hp l).le,⟨(div_pos (hp _) (hp _)).le,(div_le_one (hp l)).mpr ?_⟩,?_,?_⟩⟩
    · linarith [hs l,hp (true::l)]
    · simp only [u]
      field_simp [(hp l).ne']
    · have := (hp l).ne'
      simp only [u]
      field_simp
      linarith [hs l]
  rw [(binaryFlow_tree hu).eq_splitMass,h₁.eq_splitMass]

omit [IsProbabilityMeasure P] in
/-- The bridge depends continuously on the cell masses. -/
theorem tendsto_bridgeHaar {Q : ℕ → Measure (ℕ → Bool)} (hp : ∀ l, 0 < binaryMass P l)
    (h : ∀ l, Tendsto (fun j => binaryMass (Q j) l) atTop (𝓝 (binaryMass P l))) (z : List Bool → Bool → ℝ) (l : List Bool) :
    Tendsto (fun j => bridgeHaar (Q j) z l) atTop (𝓝 (bridgeHaar P z l)) := by
  have h₁ (l : List Bool) : Tendsto (fun j => binaryTransition (Q j) l) atTop (𝓝 (binaryTransition P l)) :=
    (h _).div (h _) (hp l).ne'
  have h₂ (l : List Bool) : Tendsto (fun j => gaussianSplit (Q j) z l) atTop (𝓝 (gaussianSplit P z l)) := by
    have a := h (false::l)
    have b := h (true::l)
    have s := a.add b
    have hs := (add_pos (hp (false::l)) (hp (true::l))).ne'
    exact (((a.sqrt.mul_const _).mul b).sub (a.mul (b.sqrt.mul_const _))).div (s.mul s) (mul_ne_zero hs hs)
  have h₃ (l : List Bool) : Tendsto (fun j => bridgeMass (Q j) z l) atTop (𝓝 (bridgeMass P z l)) := by
    induction l with
    | nil => exact tendsto_const_nhds
    | cons b l ih =>
      cases b
      · exact (ih.mul (h₁ l)).add ((h l).mul (h₂ l))
      · exact (ih.mul (tendsto_const_nhds.sub (h₁ l))).add ((h l).mul (h₂ l).neg)
  exact ((h₃ (false::l)).sub (h₃ (true::l))).const_mul _

/-- For a fixed source, counts close to their means give coefficients close to the bridge, uniformly over the laws. -/
theorem exists_uniform_splits_le {c : ℝ} (hc : 0 < c) {u : SplitInput} (hu : GoodInput u)
    (l : List Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], (∀ j, c ≤ binaryMass P j*2^j.length) →
      ∀ k : List Bool → Bool → ℕ, (∀ j : List Bool, j.length ≤ l.length → ∀ i, |(k j i:ℝ)/n-binaryMass P (i::j)| ≤ 1/(N+1:ℝ)) →
        |√n*(splitHaar (coupledSplit k u) l-splitHaar (countSplit k) l)-bridgeHaar P (normalArray u)
          l| ≤ ε := by
  by_contra hn
  push Not at hn
  choose f hf Q hQ hQ₁ k hk hk₁ using hn
  have hf₁ : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hp₀ (N : ℕ) : (fun j => binaryMass (Q N) j) ∈ Set.pi univ fun _ : List Bool => Icc (0:ℝ) 1 := fun j _ =>
    ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨p,_,ψ,hψ,hp⟩ := (isCompact_univ_pi fun _ : List Bool => isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq hp₀
  obtain ⟨χ,hχ,hφ⟩ := strictMono_subseq_of_tendsto_atTop (hf₁.comp hψ.tendsto_atTop)
  let θ := ψ ∘ χ
  have hθ : Tendsto θ atTop atTop := hψ.tendsto_atTop.comp hχ.tendsto_atTop
  let φ := fun j => f (θ j)
  have hφ₁ : StrictMono φ := hφ
  have hp₁ (j : List Bool) : Tendsto (fun i => binaryMass (Q (θ i)) j) atTop (𝓝 (p j)) :=
    (tendsto_pi_nhds.mp hp j).comp hχ.tendsto_atTop
  have hp₂ (j : List Bool) : 0 < p j := by
    have h₁ : c/2^j.length ≤ p j := ge_of_tendsto' (hp₁ j) fun i => (div_le_iff₀ (by positivity)).mpr (hQ₁ (θ i) j)
    exact lt_of_lt_of_le (by positivity) h₁
  obtain ⟨P,hP,hP₁⟩ := exists_law (p := p)
    (tendsto_nhds_unique (hp₁ [])
      (tendsto_const_nhds.congr fun i => ((binaryFlow_binaryMass (Q (θ i))).1).symm)) hp₂ fun j =>
      tendsto_nhds_unique ((hp₁ _).add (hp₁ _)) ((hp₁ j).congr fun i => by
        obtain ⟨_,_,h₁,h₂⟩ := (binaryFlow_binaryMass (Q (θ i))).2 j
        rw [h₁,h₂]
        ring)
  have hp₃ (j : List Bool) : 0 < binaryMass P j := by
    rw [hP₁]
    exact hp₂ j
  let K : ℕ → List Bool → Bool → ℕ := Function.extend φ (fun i => k (θ i)) fun m j i => ⌊binaryMass P (i::j)*m⌋₊
  have hK (j : List Bool) (hj : j.length ≤ l.length) (i : Bool) :
      Tendsto (fun n : ℕ => (K n j i:ℝ)/n) atTop (𝓝 (binaryMass P (i::j))) := by
    have h₁ : Tendsto (fun s => (k (θ s) j i:ℝ)/φ s) atTop (𝓝 (binaryMass P (i::j))) := by
      have h₂ : Tendsto (fun s => (k (θ s) j i:ℝ)/φ s-binaryMass (Q (θ s)) (i::j)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun s => hk (θ s) j hj i) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ)
      have h₃ := h₂.add (hp₁ (i::j))
      simp only [sub_add_cancel,zero_add] at h₃
      rwa [hP₁]
    have h₂ : Tendsto (fun m : ℕ => (⌊binaryMass P (i::j)*m⌋₊:ℝ)/m) atTop (𝓝 (binaryMass P (i::j))) :=
      (tendsto_nat_floor_mul_div_atTop (hp₃ _).le).comp tendsto_natCast_atTop_atTop
    refine (extend_limit hφ₁ h₁ h₂).congr fun m => ?_
    by_cases h : ∃ s, φ s = m
    · obtain ⟨s,rfl⟩ := h
      simp only [K]
      rw [hφ₁.injective.extend_apply,hφ₁.injective.extend_apply]
    · simp only [K]
      rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
  have h₁ := (tendsto_sqrt_mul_splitHaar hp₃ hu hK).comp hφ₁.tendsto_atTop
  have h₂ :=
      tendsto_bridgeHaar (Q := fun i => Q (θ i)) hp₃ (fun j => by rw [hP₁]; exact hp₁ j)
        (normalArray u) l
  have h₃ := (h₁.sub h₂).abs
  rw [sub_self,abs_zero] at h₃
  obtain ⟨s,hs⟩ := (h₃.eventually (gt_mem_nhds hε)).exists
  refine absurd hs (not_lt.mpr ((hk₁ (θ s)).le.trans_eq ?_))
  have e : K (φ s) = k (θ s) := hφ₁.injective.extend_apply _ _ _
  simp only [Function.comp_apply]
  change _ = |√(φ s)*(splitHaar (coupledSplit (K (φ s)) u) l-splitHaar (countSplit (K (φ s))) l)-_|
  rw [e]

end NonparametricBayes
