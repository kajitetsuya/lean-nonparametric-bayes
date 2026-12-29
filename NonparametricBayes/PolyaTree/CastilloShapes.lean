/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeDensityRate

/-! # Fixed-order Pólya tree shapes
Castillo (2017), (1)–(3), p. 2076, and (6), p. 2078.
The argument of the shape function is the depth of the parent.
The paper assigns the shape to the child, one level deeper.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

def castilloShape (α : ℝ) (l : ℕ) : ℝ≥0 :=
  (max 8 ((l+1:ℝ)*(2:ℝ)^(2*α*(l+1:ℝ)))).toNNReal

theorem castilloShape_eq (α : ℝ) (l : ℕ) :
    (castilloShape α l : ℝ) = max 8 ((l+1:ℝ)*(2:ℝ)^(2*α*(l+1:ℝ))) :=
  Real.coe_toNNReal _ (by positivity)

theorem castilloShape_pos (α : ℝ) (l : ℕ) : 0 < castilloShape α l :=
  Real.toNNReal_pos.mpr (by positivity)

theorem dyadic_decay_mem_Ioo {α : ℝ} (ha : 0 < α) : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := by
  refine ⟨by positivity,?_⟩
  rw [rpow_neg zero_le_two]
  exact inv_lt_one_of_one_lt₀ (one_lt_rpow one_lt_two ha)

theorem castilloShape_mem_Icc_add_one {α : ℝ} (ha : 0 < α) (l : ℕ) :
    (castilloShape α l : ℝ)*(((2:ℝ)^(-α))^l)^2 ∈
      Icc (l+1:ℝ) ((8+(2:ℝ)^(2*α))*(l+1:ℝ)) := by
  have he : (2:ℝ)^(2*α*(l+1:ℝ))*(((2:ℝ)^(-α))^l)^2 = (2:ℝ)^(2*α) := by
    rw [← rpow_mul_natCast zero_le_two,← rpow_mul_natCast zero_le_two,
      ← rpow_add zero_lt_two]
    congr 1
    push_cast
    ring
  have hs : (((2:ℝ)^(-α))^l)^2 ≤ 1 :=
    pow_le_one₀ (by positivity)
      (pow_le_one₀ (dyadic_decay_mem_Ioo ha).1.le (dyadic_decay_mem_Ioo ha).2.le)
  rw [castilloShape_eq,max_mul_of_nonneg _ _ (sq_nonneg _),mul_assoc,he]
  constructor
  · exact le_max_of_le_right (le_mul_of_one_le_right (by positivity) (one_le_rpow one_le_two
      (by positivity)))
  apply max_le
  · nlinarith [Nat.cast_nonneg (α := ℝ) l,
      show 0 ≤ (2:ℝ)^(2*α)*(l+1:ℝ) by positivity]
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem summable_castilloShape {α : ℝ} (ha : 0 < α) :
    Summable (fun l => (castilloShape α l : ℝ)⁻¹) := by
  obtain ⟨hb,hu⟩ := dyadic_decay_mem_Ioo ha
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one hb.le hu)
  intro l
  have hp : (0:ℝ) < castilloShape α l := by exact_mod_cast castilloShape_pos α l
  rw [inv_le_iff_one_le_mul₀' hp]
  have ht := (castilloShape_mem_Icc_add_one ha l).1
  exact (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg l)) ht).trans
    (mul_le_mul_of_nonneg_left (by
      rw [pow_two]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb.le hu.le)) hp.le)

/-- The path law `P` has cell densities between `c` and `C`, and its splits approach one half
geometrically at smoothness `α`. -/
def RegularPathTruth (P : Measure (ℕ → Bool)) (α c C : ℝ) : Prop :=
  ∀ l : List Bool,
    binaryMass P l*2^l.length ∈ Icc c C ∧
    |binaryTransition P l-1/2| ≤ C*((2:ℝ)^(-α))^l.length

theorem RegularPathTruth.regularTree_castilloShape {P : Measure (ℕ → Bool)} {α c C : ℝ}
    (h : RegularPathTruth P α c C) (ha : 0 < α) :
    RegularTree P (castilloShape α) (2^(-α)) (min c 1) (max C (2*(8+2^(2*α)))) := by
  intro l
  obtain ⟨⟨hl,hu⟩,he⟩ := h l
  have hm := castilloShape_mem_Icc_add_one ha l.length
  refine ⟨(min_le_left _ _).trans hl,hu.trans (le_max_left _ _),
    he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((min_le_right c 1).trans one_le_two)
      (by positivity : 0 ≤ (l.length+1:ℝ))).trans (mul_le_mul_of_nonneg_left hm.1 zero_le_two)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm.2 zero_le_two).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem supPosteriorRate_holderSupRate {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {α c C : ℝ} (ha : 0 < α) (hc : 0 < c) (hC : 0 ≤ C)
    (hp : P ≪ uniformPaths Bool) (h : RegularPathTruth P α c C)
    {R : ∀ n : ℕ, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))}
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (binaryLawPrior (castilloShape α)) (sampleIID (ℕ → Bool) n) (R n)) :
    SupPosteriorRate P R (holderSupRate α) :=
  (h.regularTree_castilloShape ha).supPosteriorRate_holderSupRate ha (lt_min hc zero_lt_one)
      (hC.trans (le_max_left _ _))
    (castilloShape_pos α) (summable_castilloShape ha) hp hR

end NonparametricBayes
