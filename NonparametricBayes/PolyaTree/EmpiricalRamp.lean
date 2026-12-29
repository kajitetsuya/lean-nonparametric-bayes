/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RampLaw
public import NonparametricBayes.PolyaTree.CodedMultiscale

/-! # Empirical CDF interpolation including ties
Castillo (2017), Theorem 2, p. 2079. The error of replacing
one empirical CDF by its continuous dyadic interpolant is
bounded by the observed fraction in a single cell. There is
no restriction on the sample or the point of evaluation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped unitInterval Topology
namespace NonparametricBayes

def empiricalCdf {n : ℕ} (x : Fin n → I) (t : I) :=
  (∑ i, (Iic t).indicator (1 : I → ℝ) (x i))/(n:ℝ)

def empiricalRamp {n : ℕ} (y : TreeData n) (j : ℕ) (t : I) :=
  levelIntegral (visits y) j t/(n:ℝ)

theorem rampAt_eq_indicator_Iic {j : ℕ} {t x : I}
    (hne : dyadicCode x ∉ binaryCell (pathNode (dyadicCode t) j)) :
    rampAt t j x = (Iic t).indicator (1 : I → ℝ) x := by
  rw [dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex,length_pathNode_eq,wordIndex_eq_binIndex]
      at hne
  have hn : x ≠ t := by intro he; exact hne (congrArg (fun u => binIndex u j) he)
  obtain ⟨hx,hx'⟩ := binIndex_range x j
  obtain ⟨ht,ht'⟩ := binIndex_range t j
  rw [rampAt,dyadicRamp,length_pathNode_eq,wordIndex_eq_binIndex]
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (binIndex x j:ℝ)+1 ≤ binIndex t j := by exact_mod_cast h
    have he : x ≤ t := show (x:ℝ) ≤ (t:ℝ) from le_of_mul_le_mul_right (hx'.trans (hh.trans ht))
      (by positivity : (0:ℝ) < 2^j)
    rw [dyadicUnitRamp_eq_one (by linarith),indicator_of_mem (show x ∈ Iic t from he),Pi.one_apply]
  have hh : (binIndex t j:ℝ)+1 ≤ binIndex x j := by exact_mod_cast h
  have he : t ≤ x := show (t:ℝ) ≤ (x:ℝ) from le_of_mul_le_mul_right (ht'.trans (hh.trans hx))
    (by positivity : (0:ℝ) < 2^j)
  rw [dyadicUnitRamp_eq_zero (by linarith),indicator_of_notMem (show x ∉ Iic t from
    (lt_of_le_of_ne he hn.symm).not_ge)]

theorem abs_rampAt_le_indicator_binaryCell (j : ℕ) (t x : I) :
    |rampAt t j x - (Iic t).indicator (1 : I → ℝ) x| ≤
      (binaryCell (pathNode (dyadicCode t) j)).indicator
        (1 : (ℕ → Bool) → ℝ) (dyadicCode x) := by
  by_cases h : dyadicCode x ∈ binaryCell (pathNode (dyadicCode t) j)
  · rw [indicator_of_mem h,Pi.one_apply]
    have ht : rampAt t j x ∈ Icc (0:ℝ) 1 := dyadicRamp_mem_Icc_zero _ _
    by_cases he : x ∈ Iic t
    · rw [indicator_of_mem he,Pi.one_apply]
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [indicator_of_notMem he,sub_zero,abs_of_nonneg ht.1]
    exact ht.2
  rw [rampAt_eq_indicator_Iic h,sub_self,abs_zero,indicator_of_notMem h]

theorem empiricalRamp_eq {n : ℕ} (x : Fin n → I) (j : ℕ) (t : I) :
    empiricalRamp (sampleCode dyadicCode n x) j t = (∑ i, rampAt t j (x i))/(n:ℝ) := by
  unfold empiricalRamp levelIntegral visits
  simp_rw [sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hh : pathNode (dyadicCode (x i)) j ∈ binaryLevel j :=
      mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq _ _)
  rw [sum_eq_single_of_mem _ hh]
  · have hy : dyadicCode (x i) ∈ binaryCell (pathNode (dyadicCode (x i)) j) := by
      rw [dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex,length_pathNode_eq,
          wordIndex_eq_binIndex]
    rw [sampleCode,indicator_of_mem hy,Pi.one_apply,one_mul,rampAt]
  intro l hl hne
  have hy : dyadicCode (x i) ∉ binaryCell l := by
    change ¬ pathNode (dyadicCode (x i)) l.length = l
    rw [mem_binaryLevel_iff_length_eq.mp hl]
    exact Ne.symm hne
  rw [sampleCode,indicator_of_notMem hy,zero_mul]

theorem abs_empiricalRamp_le_visits_div {n : ℕ} (x : Fin n → I) (j : ℕ) (t : I) :
    |empiricalRamp (sampleCode dyadicCode n x) j t - empiricalCdf x t| ≤
      visits (sampleCode dyadicCode n x) (pathNode (dyadicCode t) j)/(n:ℝ) := by
  rw [empiricalRamp_eq,empiricalCdf,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ← sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => abs_rampAt_le_indicator_binaryCell j t (x i)))
    (Nat.cast_nonneg _)

end NonparametricBayes
