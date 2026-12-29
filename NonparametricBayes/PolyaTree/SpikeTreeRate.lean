/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTree
public import NonparametricBayes.PolyaTree.FlowUniform
public import NonparametricBayes.PolyaTree.DepthTail

/-! # Uniform density errors for spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, Theorem 2, PDF pp. 9 and 20. The splits above a cutoff depth are close to the true ones, and the splits below it are fair. The density error is then uniform over all cells of all depths. The probability bound holds at every sample size and for every sampling law in the class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal unitInterval
namespace NonparametricBayes

theorem measure_dirichletTree_binaryCell_eq {u : SplitArray}
    (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1) (b : Bool) (l : List Bool) :
    dirichletTree Bool u (binaryCell (b::l)) = dirichletTree Bool u (binaryCell l)*ENNReal.ofReal (u l b) := by
  obtain ⟨x,hx⟩ := binaryCell_nonempty (b::l)
  have h₁ : pathNode x (l.length+1) = b::l := hx
  have h₂ := List.cons.inj h₁
  have h₃ : binaryCell (b::l) = pathCell x (l.length+1) := by rw [← binaryCell_eq_pathCell,h₁]
  have h₄ : binaryCell l = pathCell x l.length := by rw [← binaryCell_eq_pathCell,h₂.2]
  have hf : OnFace (fun _ => 1) (u l) := ⟨(hu l).2,fun i => ⟨((hu l).1 i).le,iff_of_true ((hu l).1 i) one_pos⟩⟩
  rw [h₃,h₄,dirichletTree,measure_splitTree_pathCell_eq_prod_range,
      measure_splitTree_pathCell_eq_prod_range,Finset.prod_range_succ,h₂.2,h₂.1,measure_nodeChoice_singleton_eq hf]

theorem binaryFlow_tree {u : SplitArray} (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1) :
    BinaryFlow (binaryMass (dirichletTree Bool u)) fun l => u l false := by
  refine ⟨(binaryFlow_binaryMass _).1,fun l => ?_⟩
  have h₁ (b : Bool) : binaryMass (dirichletTree Bool u) (b::l) = binaryMass (dirichletTree Bool u) l*u l b := by
    rw [binaryMass,measureReal_def,measure_dirichletTree_binaryCell_eq hu,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ((hu l).1 b).le]
    rfl
  have h₂ := (hu l).2
  rw [Fintype.sum_bool] at h₂
  have h₃ : u l true = 1-u l false := by linarith
  exact ⟨measureReal_nonneg,⟨((hu l).1 false).le,by linarith [(hu l).1 true]⟩,h₁ false,by rw [h₁ true,h₃]⟩

/-- The posterior splits are in the interior. -/
theorem posterior_interior {ρ : List Bool → Measure (Bool → ℝ)} [∀ l, IsProbabilityMeasure (ρ l)] (hρ : InteriorSplits ρ)
    {n : ℕ} (P : Measure (TreeData n)) :
    ∀ᵐ u ∂(nodePosterior ρ n ∘ₘ P), ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1 := by
  have h₁ (y : TreeData n) : ∀ᵐ u ∂nodePosterior ρ n y, ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1 := by
    rw [nodePosterior_apply]
    exact nodePrior_interior fun l =>
        (absolutelyContinuous_weightedUpdate
          (lintegral_categoricalWeight_mem_Ioo_zero (hρ l) _)).ae_le (hρ l)
  have hm : MeasurableSet {u : SplitArray | ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1} := by
    have h₂ (l : List Bool) : MeasurableSet {u : SplitArray | (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1} := by
      have h₃ (i : Bool) : Measurable fun u : SplitArray => u l i := (measurable_pi_apply i).comp (measurable_pi_apply l)
      have h₄ : MeasurableSet {u : SplitArray | ∀ i, 0 < u l i} := by
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (h₃ i)
      exact h₄.inter (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => h₃ i) measurable_const)
    rw [ofPred_forall]
    exact MeasurableSet.iInter h₂
  refine ae_iff.mpr ?_
  change (nodePosterior ρ n ∘ₘ P) {u : SplitArray | ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1}ᶜ = 0
  rw [Measure.bind_apply hm.compl (nodePosterior ρ n).aemeasurable]
  exact (lintegral_congr fun y => ae_iff.mp (h₁ y)).trans (by simp)

/-- A union bound over the nodes with a bound for every depth. -/
theorem level_union_le {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} (S : List Bool → Set Y)
    (g : ℕ → ℝ≥0∞)
    (h : ∀ l, Q (S l) ≤ g l.length) : Q (⋃ l, S l) ≤ ∑' k, 2^k*g k := by
  have he : (⋃ l, S l) ⊆ ⋃ k, ⋃ l ∈ binaryLevel k, S l := by
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨l.length,mem_iUnion₂.mpr ⟨l,mem_binaryLevel_iff_length_eq.mpr rfl,hl⟩⟩
  refine (measure_mono he).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_))
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ => g k) fun l hl => ?_).trans_eq ?_)
  · exact (h l).trans_eq (by rw [mem_binaryLevel_iff_length_eq.mp hl])
  · rw [Finset.sum_const,tree_level_card,nsmul_eq_mul]
    push_cast
    rfl

/-- The expected number of splits below the cutoff that are not fair is at most this sum. -/
def deepTail (w : ℕ → I) (α C : ℝ) (n J : ℕ) : ℝ≥0∞ :=
  ∑' k, if k < J then 0 else 2^k*((ENNReal.ofReal (w k)/ENNReal.ofReal (1-w k))^(1/2:ℝ)*
    ENNReal.ofReal (exp (2*C^3*(n*(((2:ℝ)^(-α))^k)^2/2^k))))

/-- The size of the uniform density error with splits accurate to `K*√(2^k*z)` above the cutoff. -/
def treeError (α C K z : ℝ) (J : ℕ) : ℝ :=
  let S := 3*K*√(2^J*z)+C*((2:ℝ)^(-α))^J/(1-(2:ℝ)^(-α))
  2*C*S*exp (2*(C/(1-(2:ℝ)^(-α))+S))

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ}

theorem root_sum_le (J : ℕ) : ∑ k ∈ Finset.range J, √(2^k:ℝ) ≤ 3*√(2^J:ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h₁ : √(2^(J+1):ℝ) = √2*√(2^J:ℝ) := by rw [pow_succ',sqrt_mul two_pos.le]
    have h₂ : (4/3:ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    rw [Finset.sum_range_succ,h₁]
    nlinarith [sqrt_nonneg (2^J:ℝ)]

/-- Accurate shallow splits and fair deep splits give a uniform density error. -/
theorem RegularPathTruth.abs_two_pow_le_treeError (h : RegularPathTruth P α c C) (hα : 0 < α)
    (hC : 0 ≤ C) {q u : List Bool → ℝ}
    (hq : BinaryFlow q u) {J : ℕ} {K z : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ l, l.length < J → |u l-binaryTransition P l| ≤ K*√(2^l.length*z)) (h₂ : ∀ l, J ≤ l.length → u l = 1/2)
    (l : List Bool) : |2^l.length*q l-2^l.length*binaryMass P l| ≤ treeError α C K z J := by
  let b := (2:ℝ)^(-α)
  obtain ⟨hb₀,hb₁⟩ : b ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  have hb : 0 < 1-b := by linarith
  let d := fun k => C*b^k
  let e := fun k => if k < J then K*√(2^k*z) else C*b^k
  have hd (k : ℕ) : 0 ≤ d k := by positivity
  have he (k : ℕ) : 0 ≤ e k := by
    simp only [e]
    split <;> positivity
  have hg (m : ℕ) : ∑ k ∈ Finset.range m, b^k ≤ 1/(1-b) := by
    rw [one_div,← tsum_geometric_of_lt_one hb₀.le hb₁]
    exact (summable_geometric_of_lt_one hb₀.le hb₁).sum_le_tsum _ fun k _ => by positivity
  let S := 3*K*√(2^J*z)+C*b^J/(1-b)
  have h₃ (m : ℕ) : ∑ k ∈ Finset.range m, d k ≤ C/(1-b) := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hg m) hC).trans_eq (by ring)
  have h₄ (m : ℕ) : ∑ k ∈ Finset.range m, e k ≤ S := by
    have h₅ : ∑ k ∈ Finset.range m, e k ≤ ∑ k ∈ Finset.range (J+m), e k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => he k
    refine h₅.trans ?_
    rw [Finset.sum_range_add]
    refine add_le_add ?_ ?_
    · have h₆ (k) (hk : k ∈ Finset.range J) : e k = K*√z*√(2^k:ℝ) := by
        simp only [e]
        rw [ite_eq_left (Finset.mem_range.mp hk),sqrt_mul (by positivity)]
        ring
      rw [Finset.sum_congr rfl h₆,← Finset.mul_sum,sqrt_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left (root_sum_le J) (by positivity)).trans_eq (by ring)
    · have h₆ (k) (_ : k ∈ Finset.range m) : e (J+k) = C*b^J*b^k := by
        simp only [e]
        rw [ite_eq_right (by omega),pow_add]
        ring
      rw [Finset.sum_congr rfl h₆,← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hg m) (by positivity)).trans_eq (by ring)
  have h₅ := (binaryFlow_binaryMass P).uniform_le hq (C := C) (d := d) (e := e) hC
    (fun l => by rw [mul_comm];exact (h l).1.2) hd he (fun l => (h l).2) (fun l => by
      simp only [e]
      split
      · next hl => exact h₁ l hl
      · next hl =>
        rw [h₂ l (not_lt.mp hl),abs_sub_comm]
        exact (h l).2) l
  refine h₅.trans ?_
  have h₆ : 0 ≤ ∑ k ∈ Finset.range l.length, e k := Finset.sum_nonneg fun k _ => he k
  change _ ≤ 2*C*S*exp (2*(C/(1-b)+S))
  refine mul_le_mul (mul_le_mul_of_nonneg_left (h₄ _) (by positivity)) (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_nonneg (by positivity) (h₆.trans (h₄ _)))
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith [h₃ l.length,h₄ l.length]

variable {ν : Measure (Bool → ℝ)} [IsProbabilityMeasure ν] {n : ℕ} {w : ℕ → I}

/-- The averaged posterior probability of a larger uniform density error. -/
theorem RegularPathTruth.spike_error_le (h : RegularPathTruth P α c C) (hα : 0 < α) (hc : 0 < c)
    (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) {κ : ℝ} (hκ : 0 < κ) (ht : ThickSlab ν (c/(4*C)) κ)
    (hn : 0 < n) {J : ℕ} {ω : ℝ} (hω : 0 < ω) (hw : ∀ k < J, ω ≤ w k) {x H D : ℝ} (hx : 0 < x) (hH : 0 < H)
    (hD : 0 ≤ D) (h₁ : H*√(2^J*(x/n)) ≤ 1) (h₂ : 4*C*H/c*√(2^J*(x/n)) ≤ c/(4*C)) :
    (nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n)
      {u | ¬∀ l, |2^l.length*binaryMass (dirichletTree Bool u) l-2^l.length*binaryMass P l| ≤
        treeError α C (4*C*H/c+D) (x/n) J} ≤
      2^J*ENNReal.ofReal (4*exp (-(C*H^2*x/8))+2*√(n:ℝ)/(ω*κ*(c/(4*C)))*exp (1-c*D^2*x))+deepTail w α C n J := by
  have hC : 0 < C := hc.trans_le ((h []).1.1.trans (h []).1.2)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let Q := nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n
  let K := 4*C*H/c+D
  let a := ENNReal.ofReal (4*exp (-(C*H^2*x/8))+2*√(n:ℝ)/(ω*κ*(c/(4*C)))*exp (1-c*D^2*x))
  let v := fun k => (ENNReal.ofReal (w k)/ENNReal.ofReal (1-w k))^(1/2:ℝ)*
    ENNReal.ofReal (exp (2*C^3*(n*(((2:ℝ)^(-α))^k)^2/2^k)))
  let S : List Bool → Set SplitArray := fun l => if l.length < J then
    {u | K*√(2^l.length*x/n) < |u l false-binaryTransition P l|} else {u | u l ≠ fairSplit}
  have h₃ (l : List Bool) : Q (S l) ≤ if l.length < J then a else v l.length := by
    by_cases hl : l.length < J
    · simp only [S,ite_eq_left hl]
      have h₄ : √(2^l.length*x/n) ≤ √(2^J*(x/n)) := by
        rw [mul_div_assoc]
        refine sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact pow_le_pow_right₀ one_le_two hl.le
      have hw₀ := hω.trans_le (hw _ hl)
      refine (h.shallow_le hc hν hκ ht hn l hw₀ hx hH hD
          ((mul_le_mul_of_nonneg_left h₄ hH.le).trans h₁)
        ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans h₂)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := hw _ hl
      gcongr
    · simp only [S,ite_eq_right hl]
      exact h.deep_le hc hν n w l
  have h₄ := level_union_le S (fun k => if k < J then a else v k) h₃
  have h₅ : ∑' k, 2^k*(if k < J then a else v k) ≤ 2^J*a+deepTail w α C n J := by
    have h₆ (k : ℕ) : 2^k*(if k < J then a else v k) = (if k < J then 2^k*a else 0)+(if k < J then 0 else 2^k*v k) := by
      split <;> simp
    rw [tsum_congr h₆,tsum_add]
    refine add_le_add_left ?_ _
    rw [tsum_eq_sum (s := Finset.range J) fun k hk => ite_eq_right (mt Finset.mem_range.mpr hk),
      Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk),← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have h₇ : ∑ k ∈ Finset.range J, 2^k ≤ 2^J := (Nat.geomSum_lt le_rfl fun _ hk => Finset.mem_range.mp hk).le
    exact_mod_cast h₇
  refine (measure_mono_ae ?_).trans (h₄.trans h₅)
  filter_upwards [posterior_interior (interiorSplits_spikeTree w hν) (sampleLaw P n)] with u hu hb
  by_contra hn'
  refine hb ?_
  rw [mem_iUnion,not_exists] at hn'
  refine h.abs_two_pow_le_treeError hα hC.le (binaryFlow_tree hu) (K := K) (by positivity)
      (fun l hl => ?_) fun l hl => ?_
  · have h₆ := hn' l
    simp only [S,ite_eq_left hl] at h₆
    rw [← mul_div_assoc]
    exact not_lt.mp h₆
  · have h₆ := hn' l
    simp only [S,ite_eq_right (not_lt.mpr hl)] at h₆
    rw [show u l = fairSplit from not_not.mp h₆]
    rfl

end NonparametricBayes
