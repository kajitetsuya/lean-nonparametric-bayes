/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.FilterComparison

/-! # A summable profile with uniform prefix bounds
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26. The envelope follows from a first-order power tail comparison at the real effective dimension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset
open scoped Topology
variable {N : ℝ}

def decay (N : ℝ) (i : ℕ) :=
  if freq i ≤ N then (1:ℝ) else (N/freq i)^(3/2:ℝ)

theorem decay_bounds (hN : 1 ≤ N) (i : ℕ) : decay N i ∈ Ioc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans_le hN
  have hx := zero_lt_one.trans_le (freq_ge i)
  unfold decay
  split
  · exact ⟨one_pos,le_rfl⟩
  rename_i h
  exact ⟨by positivity,rpow_le_one (by positivity) ((div_le_one hx).mpr (le_of_not_ge h))
    (by norm_num)⟩

theorem decay_potential (hN : 1 ≤ N) (J : ℕ) (hJ : N ≤ J) (i : ℕ) :
    let F := fun j : ℕ => 2*N^(3/2:ℝ)*(↑(max J j):ℝ)^(-(1/2):ℝ)
    decay N i ≤ (if i < J then 1 else 0) + (F i - F (i+1)) := by
  intro F
  by_cases hi : i < J
  · have he : F i = F (i+1) := by simp only [F,max_eq_left hi.le,max_eq_left (show i+1 ≤ J from hi)]
    rw [ite_eq_left hi,he,sub_self,add_zero]
    exact (decay_bounds hN i).2
  have hm := le_of_not_gt hi
  have he : N ≤ (i:ℝ) := hJ.trans (Nat.cast_le.mpr hm)
  have hp := zero_lt_one.trans_le hN
  have ht := hp.trans_le he
  have hx := next_power_bound ht (by norm_num : 0 < (1/2:ℝ))
  rw [show -(1/2:ℝ)-1= -(3/2) by norm_num,rpow_neg (by positivity)] at hx
  rw [ite_eq_right hi,zero_add,decay,ite_eq_right (by unfold freq;linarith : ¬freq i ≤ N)]
  unfold F freq
  rw [max_eq_right hm,max_eq_right (show J ≤ i+1 by omega),Nat.cast_add,Nat.cast_one,
    div_rpow hp.le (by positivity)]
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ N^(3/2:ℝ) by positivity)]

theorem decay_sum (hN : 1 ≤ N) (m : ℕ) : ∑ i ∈ range m, decay N i ≤ 4*N := by
  let J := ⌈N⌉₊
  let F := fun j : ℕ => 2*N^(3/2:ℝ)*(↑(max J j):ℝ)^(-(1/2):ℝ)
  have hJ : N ≤ J := Nat.le_ceil _
  have hJ' : (J:ℝ) ≤ 2*N := by
    have h : (J:ℝ) < N+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hp := zero_lt_one.trans_le hN
  have he : F 0 ≤ 2*N := by
    unfold F
    rw [max_eq_left (Nat.zero_le _),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hJ
      (by norm_num : -(1/2:ℝ) ≤ 0)) (by positivity : 0 ≤ N^(3/2:ℝ))).trans_eq ?_
    rw [← rpow_add hp,show (3/2:ℝ) + -(1/2)=1 by norm_num,rpow_one]
  have hc : (∑ i ∈ range m, if i < J then (1:ℝ) else 0) ≤ J := by
    rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show ((range m).filter fun i => i < J).card ≤ J by
      simpa using Finset.card_le_card (show (range m).filter (fun i => i < J) ⊆ range J from
        fun i hi => mem_range.mpr (mem_filter.mp hi).2))
  have hh : ∑ i ∈ range m, decay N i ≤
      ∑ i ∈ range m, ((if i < J then 1 else 0) + (F i-F (i+1))) :=
    sum_le_sum fun i _ => decay_potential hN J hJ i
  rw [sum_add_distrib,sum_range_sub'] at hh
  linarith [show 0 ≤ F m by unfold F;positivity]

end NonparametricBayes.AdaptiveCredibleBall
