/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RegularConsequences
public import NonparametricBayes.PolyaTree.CountBias

/-! # Shape profiles and the correction to each split
Castillo (2017), Theorem 3, pp. 2080–2081. Allow a monotone
factor between one and the square root of the child depth.
The shape itself can vary within a fixed multiplicative band.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
namespace NonparametricBayes

def ShapeProfile (a : ℕ → ℝ≥0) (d A : ℝ) (s : ℕ → ℝ) :=
  Monotone s ∧ 0 < A ∧ ∀ j, 1 ≤ s j ∧ s j ≤ √(j+1:ℝ) ∧
    √(a j:ℝ)*d^j ∈ Icc (s j) (A*s j)

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0} {n : ℕ} {s : ℕ → ℝ}
    {b d c C H A : ℝ}

theorem sqrt_mul_branchRadius_le_sqrt_length (ha : ∀ j, 0 < a j) (hh : 0 < H)
    (P : Measure (ℕ → Bool)) (n : ℕ) (l : List Bool) :
    √(a l.length:ℝ)*branchRadius P a n H l ≤ H*√(l.length+1:ℝ) := by
  have hp := expectedShape_pos ha n P l
  have he : (a l.length:ℝ) ≤ expectedShape a n P l := by
    unfold expectedShape
    linarith [NNReal.coe_nonneg (a l.length),mul_nonneg (Nat.cast_nonneg n)
      (show 0 ≤ binaryMass P l from measureReal_nonneg)]
  rw [branchRadius,sqrt_div (by positivity),← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (sqrt_pos.mpr hp),mul_comm (√(a l.length:ℝ))]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (by positivity)

theorem ShapeProfile.scale_le (hs : ShapeProfile a d A s)
    (hb : 0 < b) (hbd : b ≤ d) (j : ℕ) :
    √(a j:ℝ)*b^j ≤ A*√(j+1:ℝ) := by
  have hu := hs.2.2 j
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbd _) (sqrt_nonneg _)).trans
    (hu.2.2.2.trans (mul_le_mul_of_nonneg_left hu.2.1 hs.2.1.le))

variable [IsProbabilityMeasure P]

theorem CenteredSplits.shape_half_le {u : List Bool → ℝ} (hu : CenteredSplits P a n H u)
    (h : ProcessRegular P a b d c C) (hs : ShapeProfile a d A s)
    (hb : 0 < b) (hbd : b ≤ d) (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H)
    (l : List Bool) :
    √(a l.length:ℝ)*|1-2*u l| ≤ (4*H+2*C*A)*√(l.length+1:ℝ) := by
  have ha := h.positive_shape hc
  have he : |1-2*u l| ≤ 4*branchRadius P a n H l + 2*C*b^l.length := by
    rw [show 1-2*u l = -2*(u l-1/2) by ring,abs_mul,abs_neg,abs_of_pos zero_lt_two]
    linarith [abs_sub_le (u l) (shrinkSplit a n P l) (1/2),hu l,
      abs_shrinkSplit_le P n ha l,(h l).2.1]
  refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
  linarith [sqrt_mul_branchRadius_le_sqrt_length ha hh P n l,
    mul_le_mul_of_nonneg_left (hs.scale_le hb hbd l.length) hC]

theorem CenteredSplits.abs_countCorrection_le_sqrt {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b d c C) (hs : ShapeProfile a d A s)
    (hb : 0 < b) (hbd : b ≤ d) (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H)
    (l : List Bool) :
    |countCorrection a y l| ≤ √(a l.length:ℝ)*((4*H+2*C*A)*√(l.length+1:ℝ)) := by
  rw [countCorrection,abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu.shape_half_le h hs hb hbd hc hC hh l)
    (sqrt_nonneg _))
  rw [← mul_assoc,Real.mul_self_sqrt (NNReal.coe_nonneg _)]

end NonparametricBayes
