/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.CrowdedRanks
public import NonparametricBayes.RegressionTree.UnsplitIntervals

/-! # Error in the first fitted middle leaf
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(ii), PDF p. 21. A minimum-distance pair of cuts
can make every point of a true third share a single terminal
cell. The true grids are regular. The fitted grid is not.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

def middleRank (m : ℕ) (x : ℝ) := ⌈(x-1/3)*(3*m)⌉₊

theorem middle_rank {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo (1/3:ℝ) (2/3)) :
    1 ≤ middleRank m x ∧ middleRank m x ≤ m ∧
      ∀ j : ℕ, middleRank m x ≤ j ↔ x ≤ 1/3+j/(3*(m:ℝ)) := by
  have hp : 0 < (m:ℝ) := by positivity
  have h₁ := sub_pos.mpr hx.1
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,fun j => ?_⟩
  · nlinarith [hx.2]
  rw [middleRank,Nat.ceil_le,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]

def middleFit (L : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  a (route L 0 (2^L+(2^L)^2) (middleRank (2^L) x))

theorem middleFit_eq (L : ℕ) (a : ℕ → ℝ) (x : ℝ) (hx : x ∈ Ioo (1/3:ℝ) (2/3)) :
    middleFit L a x = a (2^L+1) := by
  obtain ⟨hl,hu,_⟩ := middle_rank (by positivity : 0 < 2^L) hx
  rw [middleFit,middle_leaf_eq _ _ hl hu]

theorem le_middle_error (L : ℕ) (a : ℕ → ℝ) :
    ENNReal.ofReal (1/1728) ≤
      ∫⁻ x in Ioo (1/3:ℝ) (2/3), ENNReal.ofReal ((x-middleFit L a x)^2) := by
  have h := le_interval_error (a := 1/3) (w := 1/3) (s := 1) (by norm_num)
    (by norm_num) 0 (a (2^L+1)) (middleFit L a)
    (fun x hx => middleFit_eq L a x (by norm_num at hx ⊢;exact hx))
  norm_num [linearError] at h ⊢
  exact h

theorem eventually_lt_lintegral_middleFit (C : ℝ) : ∀ᶠ L : ℕ in atTop, ∀ a : ℕ → ℝ,
    ENNReal.ofReal ((C*((2:ℝ)^L)⁻¹)^2) <
      ∫⁻ x in Ioo (1/3:ℝ) (2/3), ENNReal.ofReal ((x-middleFit L a x)^2) := by
  have hh := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2))).const_mul C
  rw [mul_zero] at hh
  have ht := hh.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1728))] with L hl
  exact fun a => lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hl)
    (le_middle_error L a)

theorem empty_depth (L : ℕ) :
    depthOK L (2^L) ∧ ¬depthOK L (2^L-1) := by
  have hp : 0 < 2^L := by positivity
  rw [depth_iff,depth_iff]
  omega

end NonparametricBayes.RegressionTree
