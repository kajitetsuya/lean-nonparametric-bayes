/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DepthBudget
public import NonparametricBayes.PolyaTree.TreeSplitDeviation

/-! # Deterministic bias and probability bound on each level
Castillo (2017), Theorem 1, p. 2078 and pp. 2083–2085.
Use powers of b in (0,1) to express dyadic Hölder decay.
No observation count or posterior draw is fixed in the hypotheses.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes

def RegularTree (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (b c C : ℝ) : Prop :=
  ∀ l : List Bool,
    c ≤ binaryMass P l*2^l.length ∧ binaryMass P l*2^l.length ≤ C ∧
    |binaryTransition P l-1/2| ≤ C*b^l.length ∧
    2*(a l.length:ℝ)*(b^l.length)^2 ∈ Icc (c*(l.length+1:ℝ)) (C*(l.length+1:ℝ))

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b c C : ℝ} {m n : ℕ}

omit [IsProbabilityMeasure P] in
theorem RegularTree.length_add_one_le_expectedShape (h : RegularTree P a b c C) (hb : 0 < b)
    (hc : 0 < c)
    (hm : (m+1:ℝ)*2^m ≤ n*(b^m)^2) (l : List Bool) :
    c*(l.length+1:ℝ) ≤ expectedShape a n P l * depthWidth b m l.length ^ 2 :=
  le_depthWidth_information hb hc (by positivity) measureReal_nonneg (h l).1 (h l).2.2.2.1 hm

theorem RegularTree.abs_shrinkSplit_le (h : RegularTree P a b c C) (hb : 0 < b) (hu : b ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : ∀ j, 0 < a j)
    (hm : (m+1:ℝ)*2^m ≤ n*(b^m)^2) (l : List Bool) :
    |shrinkSplit a n P l-binaryTransition P l| ≤ C^2/c*depthWidth b m l.length := by
  let A := expectedShape a n P l
  let w := depthWidth b m l.length
  let z := 2*(a l.length:ℝ)
  have hz : 0 < z := mul_pos zero_lt_two (by exact_mod_cast ha _)
  have hp : 0 ≤ binaryMass P l := measureReal_nonneg
  have hA : 0 < A := add_pos_of_pos_of_nonneg hz (mul_nonneg (Nat.cast_nonneg n) hp)
  have hw : 0 < w := depthWidth_pos hb m _
  have he : shrinkSplit a n P l-binaryTransition P l = z*(1/2-binaryTransition P l)/A := by
    rw [shrinkSplit,((binaryFlow_binaryMass P).2 l).2.2.1]
    change _ / A - _ = _
    rw [sub_eq_iff_eq_add,div_eq_iff hA.ne',add_mul,div_mul_cancel₀ _ hA.ne']
    unfold A z expectedShape
    ring
  rw [he,abs_div,abs_mul,abs_of_pos hz,abs_of_pos hA,abs_sub_comm,div_le_iff₀ hA]
  have hs : z*(b^l.length)^2 ≤ C*(l.length+1:ℝ) := (h l).2.2.2.2
  have ht : c*(l.length+1:ℝ) ≤ A*w^2 := h.length_add_one_le_expectedShape hb hc hm l
  have hw' : w ≤ b^l.length := (depthWidth_le hb hu m _).2
  have hh : z*b^l.length*c ≤ C*w*A := by
    apply le_of_mul_le_mul_right _ (pow_pos hb l.length)
    linarith [mul_le_mul_of_nonneg_right hs hc.le,mul_le_mul_of_nonneg_left ht hC,
      mul_le_mul_of_nonneg_left hw' (mul_nonneg (mul_nonneg hC hA.le) hw.le)]
  refine (mul_le_mul_of_nonneg_left (h l).2.2.1 hz.le).trans ?_
  change _ ≤ C^2/c*w*A
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left hh hC]

end NonparametricBayes
