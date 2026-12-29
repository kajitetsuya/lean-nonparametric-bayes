/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.HaarDeviation

/-! # Deterministic comparison to empirical counts
Castillo (2017), Theorem 3, p. 2081, and (11), p. 2080.
At each split, the discrepancy in count units propagates
linearly with opposite corrections in the two children.
No lower bound on the number of visits is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal
namespace NonparametricBayes

variable {n : ℕ} {a : ℕ → ℝ≥0}

def countBias (a : ℕ → ℝ≥0) (y : TreeData n) (l : List Bool) :=
  (n:ℝ)*binaryMass (meanPosteriorLaw a y) l - visits y l

def countCorrection (a : ℕ → ℝ≥0) (y : TreeData n) (l : List Bool) :=
  (a l.length:ℝ)*(1-2*posteriorSplit a y l)

theorem two_eq_add_visits (ha : ∀ j, 0 < a j) (y : TreeData n) (l : List Bool) :
    (2*(a l.length:ℝ)+visits y l)*posteriorSplit a y l = (a l.length:ℝ)+visits y (false::l) := by
  have hp : 0 < (a l.length:ℝ) := by exact_mod_cast ha _
  exact mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg (by positivity) (visits_nonneg y l)).ne'

theorem countBias_empty (ha : ∀ j, 0 < a j) (y : TreeData n) : countBias a y [] = 0 := by
  rw [countBias,(binaryFlow_meanPosteriorLaw ha y).1]
  simp [visits,binaryCell,pathNode]

theorem countBias_children_eq (ha : ∀ j, 0 < a j) (y : TreeData n) (l : List Bool) :
    countBias a y (false::l) = countBias a y l*posteriorSplit a y l + countCorrection a y l ∧
    countBias a y (true::l) = countBias a y l*(1-posteriorSplit a y l) - countCorrection a y l := by
  obtain ⟨_,_,h₀,h₁⟩ := (binaryFlow_meanPosteriorLaw ha y).2 l
  unfold countBias countCorrection
  rw [h₀,h₁]
  constructor <;> linarith [two_eq_add_visits ha y l,visits_add y l]

theorem abs_countBias_le (ha : ∀ j, 0 < a j) (y : TreeData n)
    {E : ℕ → ℝ} (hE : ∀ l, |countCorrection a y l| ≤ E l.length) (l : List Bool) :
    |countBias a y l| ≤ ∑ j ∈ range l.length, E j := by
  induction l with
  | nil => simp [countBias_empty ha]
  | cons i l ih =>
    have ht := ((binaryFlow_meanPosteriorLaw ha y).2 l).2.1
    have hv (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
        |countBias a y l*t| ≤ ∑ j ∈ range l.length, E j := by
      rw [abs_mul,abs_of_nonneg h.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans ih
    rw [List.length_cons,sum_range_succ]
    cases i
    · rw [(countBias_children_eq ha y l).1]
      exact (abs_add_le _ _).trans (add_le_add (hv _ ht) (hE l))
    rw [(countBias_children_eq ha y l).2]
    exact (abs_sub _ _).trans (add_le_add (hv _ ⟨sub_nonneg.mpr ht.2,
      sub_le_self _ ht.1⟩) (hE l))

theorem countBias_haar_le (ha : ∀ j, 0 < a j) (y : TreeData n)
    {E : ℕ → ℝ} (hE : ∀ l, |countCorrection a y l| ≤ E l.length) (l : List Bool) :
    |haarMass (countBias a y) l| ≤ 2*(√2)^l.length*(∑ j ∈ range (l.length+1), E j) := by
  rw [haarMass,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√2)^l.length)]
  have h (b : Bool) : |countBias a y (b::l)| ≤ ∑ j ∈ range (l.length+1), E j :=
    abs_countBias_le ha y hE _
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h false) (h true)))
    (by positivity)).trans_eq ?_
  ring

theorem countCorrection_le (ha : ∀ j, 0 < a j) (y : TreeData n) (l : List Bool) :
    |countCorrection a y l| ≤ (a l.length:ℝ) := by
  have ht := ((binaryFlow_meanPosteriorLaw ha y).2 l).2.1
  rw [countCorrection,abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (abs_le.mpr
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)

end NonparametricBayes
