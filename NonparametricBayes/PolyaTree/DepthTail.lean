/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DepthBias

/-! # Simultaneous split errors on a regular binary tree
Castillo (2017), Theorem 1, p. 2078 and pp. 2083–2086.
A single geometric tail controls the countably many levels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
namespace NonparametricBayes

def splitTube (P : Measure (ℕ → Bool)) (b H : ℝ) (m : ℕ) : Set SplitArray :=
  {u | ∀ l, |u l false-binaryTransition P l| ≤ H*depthWidth b m l.length}

theorem measurableSet_splitTube (P : Measure (ℕ → Bool)) (b H : ℝ) (m : ℕ) :
    MeasurableSet (splitTube P b H m) := by
  rw [splitTube,ofPred_forall]
  refine MeasurableSet.iInter fun l => measurableSet_le ?_ measurable_const
  fun_prop

theorem tree_level_card (k : ℕ) : (binaryLevel k).card = 2^k := by
  have h (l : ℕ) := sum_binaryLevel_succ l (fun _ => (1:ℝ))
  induction k with
  | zero => simp [binaryLevel_zero]
  | succ k ih =>
    have he := h k
    simp only [Finset.sum_const,nsmul_eq_mul,ih,mul_one,one_add_one_eq_two] at he
    rw [pow_succ]
    exact_mod_cast he

theorem tree_union_le {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    (S : List Bool → Set Y) {D : ℝ} (hd : 2*exp (-D) ≤ 1/2)
    (h : ∀ l, Q (S l) ≤ ENNReal.ofReal (8*exp (-D*(l.length+1:ℝ)))) :
    Q (⋃ l, S l) ≤ ENNReal.ofReal (16*exp (-D)) := by
  let r := 2*exp (-D)
  have hr : 0 ≤ r := by unfold r;positivity
  have ht : r ≤ 1/2 := hd
  have hu : r < 1 := by linarith
  have hl (k : ℕ) : Q (⋃ l ∈ binaryLevel k, S l) ≤ ENNReal.ofReal (8*exp (-D)*r^k) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun l h₀ => (h l).trans_eq
      (show _ =
        ENNReal.ofReal (8*exp (-D*(k+1:ℝ))) by rw [mem_binaryLevel_iff_length_eq.mp h₀]))).trans_eq
          ?_
    rw [Finset.sum_const,tree_level_card,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold r
    rw [mul_add,mul_one,exp_add,mul_comm (-D) (k:ℝ),exp_natCast_mul,mul_pow]
    push_cast
    ring
  have he : (⋃ l, S l) ⊆ ⋃ k, ⋃ l ∈ binaryLevel k, S l := by
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨l.length,mem_iUnion₂.mpr ⟨l,mem_binaryLevel_iff_length_eq.mpr rfl,hl⟩⟩
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ((tsum_le_tsum hl).trans ?_))
  have hs := (hasSum_geometric_of_lt_one hr hu).mul_left (8*exp (-D))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,hs.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-r)]
  nlinarith [mul_le_mul_of_nonneg_right ht (exp_pos (-D)).le]

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b c C H : ℝ} {m n : ℕ}

theorem RegularTree.measure_averagedTree_le (h : RegularTree P a b c C) (hb : 0 < b) (hu : b ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : ∀ j, 0 < a j)
    (hm : (m+1:ℝ)*2^m ≤ n*(b^m)^2) (hH : 0 < H) (ht : H*b^m ≤ 1)
    (hd : 2*exp (-(c*H^2/256)) ≤ 1/2) :
    averagedTree P a n (splitTube P b (2*H+C^2/c) m)ᶜ ≤ ENNReal.ofReal (16*exp (-(c*H^2/256))) := by
  let S := fun l : List Bool => {z : SplitArray |
    (2*H+C^2/c)*depthWidth b m l.length < |z l false-binaryTransition P l|}
  have hi := isProbabilityMeasure_averagedTree P a n
  have he : (splitTube P b (2*H+C^2/c) m)ᶜ ⊆ ⋃ l, S l := by
    intro z hz
    rw [splitTube,mem_compl_iff,mem_ofPred_eq,not_forall] at hz
    obtain ⟨l,hl⟩ := hz
    exact mem_iUnion.mpr ⟨l,lt_of_not_ge hl⟩
  refine (measure_mono he).trans (tree_union_le S hd ?_)
  intro l
  let w := depthWidth b m l.length
  have hw : 0 < w := depthWidth_pos hb m _
  have ht' : H*w ≤ 1 := (mul_le_mul_of_nonneg_left (depthWidth_le hb hu m l.length).1 hH.le).trans ht
  have hh := measureReal_averagedTree_le_exp P n ha l (mul_pos hH hw) ht'
  rw [← ofReal_measureReal (measure_ne_top (averagedTree P a n) (S l))]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono ?_).trans (hh.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (by norm_num)))
  · intro z hz
    change (2*H+C^2/c)*w < |z l false-binaryTransition P l| at hz
    change 2*(H*w) < |z l false-shrinkSplit a n P l|
    have hj : |shrinkSplit a n P l-binaryTransition P l| ≤ C^2/c*w :=
        h.abs_shrinkSplit_le hb hu hc hC ha hm l
    linarith [abs_sub_le (z l false) (shrinkSplit a n P l) (binaryTransition P l)]
  have hm' : c*(l.length+1:ℝ) ≤ expectedShape a n P l*w^2 :=
      h.length_add_one_le_expectedShape hb hc hm l
  linarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg H)]

end NonparametricBayes
