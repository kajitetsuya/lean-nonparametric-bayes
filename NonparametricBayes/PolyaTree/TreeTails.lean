/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.FlatSplits

/-! # Uniform tail bounds for the Haar coefficients of a tree
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. The first levels have weight one, the next ones have positive weights, and the splits below the cutoff are fair with high probability. The confidence levels can grow with the depth. All bounds hold at every sample size and depend on the truth only through the constants of its class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ} {n : ℕ}

/-- The splits are accurate above the cutoff `J` and fair below it. -/
def AccurateSplits (P : Measure (ℕ → Bool)) (K : ℝ) (x : ℕ → ℝ) (n J : ℕ) (u : SplitArray) : Prop :=
  ∀ l : List Bool, if l.length < J then |u l false-binaryTransition P l| ≤ K*√(2^l.length*x l.length/n) else u l = fairSplit

/-- The bound for the probability that one split at depth `k` is not accurate. -/
def splitTail (c C H D κ ω : ℝ) (x : ℕ → ℝ) (n m k : ℕ) : ℝ :=
  4*exp (-(C*H^2*x k/8))+4*exp (-(c*D^2*x k/256))+if k ≤ m then 0 else 2*√(n:ℝ)/(ω*κ*(c/(4*C)))*exp (1-c*D^2*x k)

/-- The averaged posterior probability that some split is not accurate. -/
theorem RegularPathTruth.accurate_splits_le (h : RegularPathTruth P α c C) (hc : 0 < c)
    {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i)
    {κ : ℝ} (hκ : 0 < κ) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ) {w : ℕ → I} (hn : 0 < n) {m J : ℕ}
    (hm : ∀ k ≤ m, w k = 1) {ω : ℝ} (hω : 0 < ω) (hw : ∀ k < J, ω ≤ w k) {x : ℕ → ℝ} (hx : ∀ k, 1 ≤ x k) {H D : ℝ}
    (hH : 0 < H) (hD : 0 < D) (h₀ : ∀ k < J, 2^k*x k/n ≤ 1) (h₁ : ∀ k < J, H*√(2^k*x k/n) ≤ 1)
    (h₂ : ∀ k < J, 4*C*H/c*√(2^k*x k/n) ≤ min (1/2) (c/(4*C))) :
    (nodePosterior (spikeTree w (dirichletLaw a)) n ∘ₘ sampleLaw P n)
      {u | ¬AccurateSplits P (4*C*H/c+2*(a false+a true)/c+D) x n J u} ≤
      ∑ k ∈ Finset.range J, 2^k*ENNReal.ofReal (splitTail c C H D κ ω x n m k)+deepTail w α C n J := by
  have hC : 0 < C := hc.trans_le ((h []).1.1.trans (h []).1.2)
  have hν : ∀ᵐ p ∂dirichletLaw a, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := dirichlet_interior ha
  let Q := nodePosterior (spikeTree w (dirichletLaw a)) n ∘ₘ sampleLaw P n
  let K := 4*C*H/c+2*(a false+a true)/c+D
  let g := fun k => ENNReal.ofReal (splitTail c C H D κ ω x n m k)
  let v := fun k => (ENNReal.ofReal (w k)/ENNReal.ofReal (1-w k))^(1/2:ℝ)*
    ENNReal.ofReal (exp (2*C^3*(n*(((2:ℝ)^(-α))^k)^2/2^k)))
  let S : List Bool → Set SplitArray := fun l => if l.length < J then
    {u | K*√(2^l.length*x l.length/n) < |u l false-binaryTransition P l|} else {u | u l ≠ fairSplit}
  have h₃ (l : List Bool) : Q (S l) ≤ if l.length < J then g l.length else v l.length := by
    by_cases hl : l.length < J
    · simp only [S,ite_eq_left hl]
      have hx₀ := one_pos.trans_le (hx l.length)
      by_cases hl' : l.length ≤ m
      · refine (h.flat_split_le hc ha hn l (hm _ hl') (hx _) hH hD (h₀ _ hl) (h₁ _ hl)
          ((h₂ _ hl).trans (min_le_left _ _))).trans_eq ?_
        simp only [g,splitTail,ite_eq_left hl',add_zero]
      · have hw₀ := hω.trans_le (hw _ hl)
        refine (measure_mono fun u hu => ?_).trans
            ((h.shallow_le hc hν hκ ht hn l hw₀ hx₀ hH hD.le (h₁ _ hl)
          ((h₂ _ hl).trans (min_le_right _ _))).trans (ENNReal.ofReal_le_ofReal ?_))
        · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) hu
          have : (0:ℝ) ≤ 2*(a false+a true)/c := by positivity
          simp only [K]
          linarith
        · simp only [splitTail,ite_eq_right hl']
          have h₄ := hw _ hl
          have h₅ : 2*√(n:ℝ)/(w l.length*κ*(c/(4*C)))*exp (1-c*D^2*x l.length) ≤
              2*√(n:ℝ)/(ω*κ*(c/(4*C)))*exp (1-c*D^2*x l.length) := by gcongr
          linarith [exp_pos (-(c*D^2*x l.length/256))]
    · simp only [S,ite_eq_right hl]
      exact h.deep_le hc hν n w l
  refine (measure_mono fun u hu => ?_).trans
      ((level_union_le S (fun k => if k < J then g k else v k) h₃).trans_eq ?_)
  · by_contra hn'
    refine hu fun l => ?_
    rw [mem_iUnion,not_exists] at hn'
    have h₆ := hn' l
    split
    · next hl =>
      simp only [S,ite_eq_left hl] at h₆
      exact not_lt.mp h₆
    · next hl =>
      simp only [S,ite_eq_right hl] at h₆
      exact not_not.mp h₆
  · have h₆ (k : ℕ) : 2^k*(if k < J then g k else v k) = (if k < J then 2^k*g k else 0)+(if k < J then 0 else 2^k*v k) := by
      split <;> simp
    rw [tsum_congr h₆,tsum_add]
    refine congrArg₂ _ ?_ rfl
    rw [tsum_eq_sum (s := Finset.range J) fun k hk => ite_eq_right (mt Finset.mem_range.mpr hk)]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

/-- The Haar coefficients of the truth decay faster than the square root of the cell masses. -/
theorem RegularPathTruth.haar_decay_le (h : RegularPathTruth P α c C) (hC : 0 ≤ C) (l : List Bool) :
    |haarMass (binaryMass P) l| ≤ 2*C^2*(((2:ℝ)^(-α))^l.length/(√2)^l.length) := by
  have hs : (√2)^l.length*(√2)^l.length = 2^l.length := by rw [← mul_pow,mul_self_sqrt two_pos.le]
  have hs₀ : 0 < (√2:ℝ)^l.length := by positivity
  have h₁ : binaryMass P l ≤ C/2^l.length := (le_div_iff₀ (by positivity)).mpr (h l).1.2
  rw [flow_haar_eq (binaryFlow_binaryMass P),abs_mul,abs_mul,abs_of_pos hs₀,
      abs_of_nonneg (show 0 ≤ binaryMass P l from measureReal_nonneg)]
  have h₂ : |2*binaryTransition P l-1| ≤ 2*(C*((2:ℝ)^(-α))^l.length) := by
    rw [show 2*binaryTransition P l-1 = 2*(binaryTransition P l-1/2) by ring,abs_mul,abs_of_pos (two_pos (α := ℝ))]
    exact mul_le_mul_of_nonneg_left (h l).2 two_pos.le
  calc _ ≤ (√2)^l.length*(C/2^l.length*(2*(C*((2:ℝ)^(-α))^l.length))) := by
        have : 0 ≤ C/2^l.length := by positivity
        gcongr
    _ = _ := by
        rw [← hs]
        field_simp

/-- At and below a depth where the signal is at most `z`, the scaled coefficients of the truth are at most of order `√z`. -/
theorem RegularPathTruth.haar_deep_le (h : RegularPathTruth P α c C) (hα : 0 < α) (hC : 0 ≤ C)
    {J : ℕ} {z : ℝ}
    (hz : n*(((2:ℝ)^(-α))^J)^2/2^J ≤ z) (l : List Bool) (hl : J ≤ l.length) :
    √n*|haarMass (binaryMass P) l| ≤ 2*C^2*√z := by
  obtain ⟨hb₀,hb₁⟩ : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  have hs : ((√2)^J)^2 = 2^J := by rw [← pow_mul,mul_comm,pow_mul,sq_sqrt two_pos.le]
  have h₁ : ((2:ℝ)^(-α))^l.length/(√2)^l.length ≤ ((2:ℝ)^(-α))^J/(√2)^J := by
    have h₂ := pow_le_pow_of_le_one hb₀.le hb₁.le hl
    have h₃ : (√2:ℝ)^J ≤ (√2)^l.length := pow_le_pow_right₀ (one_le_sqrt.mpr one_le_two) hl
    gcongr
  have h₂ : √n*(((2:ℝ)^(-α))^J/(√2)^J) ≤ √z := by
    refine le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hz)
    rw [mul_pow,div_pow,hs,sq_sqrt n.cast_nonneg]
    ring
  calc _ ≤ √n*(2*C^2*(((2:ℝ)^(-α))^J/(√2)^J)) := by
        refine mul_le_mul_of_nonneg_left ((h.haar_decay_le hC l).trans ?_) (sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 2*C^2*(√n*(((2:ℝ)^(-α))^J/(√2)^J)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- Accurate splits give accurate Haar coefficients at every level. -/
theorem RegularPathTruth.accurate_haar_le (h : RegularPathTruth P α c C) (hα : 0 < α) (hC : 0 ≤ C)
    {u : SplitArray}
    (hu : ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1) {K : ℝ} (hK : 0 ≤ K) (hn : 0 < n) {x : ℕ → ℝ} (hx : Monotone x)
    (hx₀ : 0 ≤ x 0) {J : ℕ} (hJ : ∀ k < J, 3*√(2^k*x k/n) ≤ 1) {z : ℝ} (hz : n*(((2:ℝ)^(-α))^J)^2/2^J ≤ z)
    (ha : AccurateSplits P K x n J u) (l : List Bool) :
    √n*|haarMass (binaryMass (dirichletTree Bool u)) l-haarMass (binaryMass P) l| ≤
      if l.length < J then haarConstant α C K*√(x l.length) else 2*C^2*√z := by
  have e (k : ℕ) : 2^k*(x k*(n:ℝ)⁻¹) = 2^k*x k/n := by ring
  split
  · next hl =>
    refine h.sqrt_le_haarConstant hα hC (binaryFlow_tree hu) hK hn hx hx₀ l (fun j hj => ?_) ?_
    · have h₁ := ha j
      rw [ite_eq_left (hj.trans_lt hl)] at h₁
      rw [e]
      exact h₁
    · rw [e]
      exact hJ _ hl
  · next hl =>
    have h₁ := ha l
    rw [ite_eq_right hl] at h₁
    have h₂ : haarMass (binaryMass (dirichletTree Bool u)) l = 0 := by
      rw [flow_haar_eq (binaryFlow_tree hu),h₁]
      simp [fairSplit]
    rw [h₂,zero_sub,abs_neg]
    exact h.haar_deep_le hα hC hz l (not_lt.mp hl)

/-- The probability that some empirical Haar coefficient up to depth `L` is not accurate. -/
theorem RegularPathTruth.empirical_levels_le (h : RegularPathTruth P α c C) (hC : 0 < C)
    (hn : 0 < n) {L : ℕ} {x : ℕ → ℝ}
    (hx : ∀ k, 0 < x k) {H : ℝ} (hH : 0 < H) (h₁ : ∀ k ≤ L, H*√(2^k*x k/n) ≤ 1) :
    sampleLaw P n {y | ¬∀ l : List Bool, l.length ≤ L →
      √n*|empiricalHaar y l-haarMass (binaryMass P) l| ≤ 2*C*H*√(x l.length)} ≤
      ∑ k ∈ Finset.range (L+1), 2^k*ENNReal.ofReal (4*exp (-(C*H^2*x k/8))) := by
  let S : List Bool → Set (TreeData n) := fun l => if l.length ≤ L then
    {y | 2*C*H*√(x l.length) < √n*|empiricalHaar y l-haarMass (binaryMass P) l|} else ∅
  let g := fun k => if k ≤ L then ENNReal.ofReal (4*exp (-(C*H^2*x k/8))) else 0
  have h₂ (l : List Bool) : sampleLaw P n (S l) ≤ g l.length := by
    by_cases hl : l.length ≤ L
    · simp only [S,g,ite_eq_left hl]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h.empirical_tail_le hC hn l (hx _) hH (h₁ _ hl))
    · simp only [S,g,ite_eq_right hl,measure_empty,le_refl]
  refine (measure_mono fun y hy => ?_).trans ((level_union_le S g h₂).trans_eq ?_)
  · by_contra hn'
    refine hy fun l hl => ?_
    rw [mem_iUnion,not_exists] at hn'
    have h₃ := hn' l
    simp only [S,ite_eq_left hl] at h₃
    exact not_lt.mp h₃
  · rw [tsum_eq_sum (s := Finset.range (L+1)) fun k hk => by
      simp only [g]
      rw [ite_eq_right (mt (fun h => Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hk),mul_zero]]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [g]
    rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end NonparametricBayes
