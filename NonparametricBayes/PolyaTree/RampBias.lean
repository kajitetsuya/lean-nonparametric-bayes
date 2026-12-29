/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.EmpiricalRamp
public import NonparametricBayes.PolyaTree.CountBias

/-! # Coarse-scale discrepancy between predicted and empirical CDFs
Castillo (2017), Theorem 2, p. 2079. Count correction bounds
through the last retained level imply a uniform bound on the
entire cumulative function and on the boundary cell count.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped unitInterval NNReal
namespace NonparametricBayes

variable {n k : ℕ} {a : ℕ → ℝ≥0} {y : TreeData n} {E : ℕ → ℝ}

theorem countBias_add (ha : ∀ j, 0 < a j) (y : TreeData n) (l : List Bool) :
    countBias a y (false::l)+countBias a y (true::l) = countBias a y l := by
  rw [(countBias_children_eq ha y l).1,(countBias_children_eq ha y l).2]
  ring

theorem correction_sum_le (hm : Monotone E) (h₀ : 0 ≤ E 0) {j k : ℕ} (hj : j ≤ k) :
    (∑ i ∈ range (j+1), E i) ≤ (k+1:ℝ)*E k := by
  calc
    _ ≤ ∑ _i ∈ range (j+1), E k := sum_le_sum fun _ hi =>
      hm ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)
    _ = (j+1:ℝ)*E k := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 1)
      (h₀.trans (hm (Nat.zero_le _)))

theorem abs_levelIntegral_le (ha : ∀ j, 0 < a j)
    (hm : Monotone E) (h₀ : 0 ≤ E 0)
    (he : ∀ l, |countCorrection a y l| ≤ E l.length) (k : ℕ) (x : I) :
    |levelIntegral (countBias a y) (k+1) x| ≤ (k+1:ℝ)^2*E k := by
  rw [levelIntegral_sum (countBias_add ha y),countBias_empty ha,zero_mul,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (j : ℕ) (hj : j ∈ range (k+1)) :
      |tentLevel (haarMass (countBias a y)) j x| ≤ (k+1:ℝ)*E k := by
    have hh (l : List Bool) (hl : l.length = j) :
        |haarMass (countBias a y) l| ≤ 2*(√2)^j*(∑ i ∈ range (j+1), E i) := by
      simpa only [hl] using countBias_haar_le ha y he l
    refine (abs_tentLevel_le hh x).trans ?_
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact correction_sum_le hm h₀ (Nat.le_of_lt_succ (mem_range.mp hj))
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one,sq,mul_assoc]

theorem sqrt_mul_levelIntegral_eq_levelIntegral (a : ℕ → ℝ≥0) (y : TreeData n) (hn : 0 < n)
    (j : ℕ) (t : I) :
    √(n:ℝ)*(levelIntegral (binaryMass (meanPosteriorLaw a y)) j t - empiricalRamp y j t) =
      levelIntegral (countBias a y) j t / √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [empiricalRamp,eq_div_iff (by positivity),mul_right_comm,← sq,sq_sqrt hp.le,
    mul_sub,mul_div_cancel₀ _ hp.ne']
  unfold levelIntegral countBias
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem empiricalRamp_remainder_le {x : Fin n → I}
    (ha : ∀ j, 0 < a j) (hn : 0 < n)
    (hm : Monotone E) (h₀ : 0 ≤ E 0)
    (he : ∀ l, |countCorrection a (sampleCode dyadicCode n x) l| ≤ E l.length)
    {M : ℝ} (hq : ∀ l, 2^l.length *
      binaryMass (meanPosteriorLaw a (sampleCode dyadicCode n x)) l ≤ M)
    (k : ℕ) (t : I) :
    √(n:ℝ)*|empiricalRamp (sampleCode dyadicCode n x) (k+1) t-empiricalCdf x t| ≤
      √(n:ℝ)*M/2^(k+1) + (k+1:ℝ)*E k/√(n:ℝ) := by
  let y := sampleCode dyadicCode n x
  let l := pathNode (dyadicCode t) (k+1)
  have hl : l.length = k+1 := length_pathNode_eq _ _
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : |countBias a y l| ≤ (k+1:ℝ)*E k :=
    (abs_countBias_le ha y he l).trans (by rw [hl];exact correction_sum_le hm h₀ le_rfl)
  have hv := hq l
  rw [hl,mul_comm] at hv
  have hw := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hv) hp.le
  have he' : visits y l ≤ n*(M/2^(k+1)) + (k+1:ℝ)*E k := by
    unfold countBias at hu
    unfold y at *
    linarith [(abs_le.mp hu).1]
  refine (mul_le_mul_of_nonneg_left (abs_empiricalRamp_le_visits_div x (k+1) t)
      (sqrt_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hp)
  rw [mul_right_comm,← sq,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne',add_mul,
    div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne',div_mul_eq_mul_div,mul_right_comm,
    ← sq,sq_sqrt hp.le,mul_div_assoc]
  exact he'

end NonparametricBayes
