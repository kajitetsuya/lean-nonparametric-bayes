/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.UnsplitIntervals
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # A Hölder obstruction for networks with a common flat grid
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2, p. 11. Use design uniform on [0,1] inside the
input interval. Only the first layer needs to have common flat
subintervals. Arbitrary later maps preserve the constraint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric RegressionTree

def knots (c : ℝ) := Set.range (fun j : ℕ => j*c)
def clipped (c x : ℝ) := min c (infDist x (knots c))
def wave (c s x : ℝ) := -s*clipped c x

variable {c s x y : ℝ}

theorem clipped_mem_Icc_zero (hc : 0 ≤ c) (x : ℝ) : clipped c x ∈ Icc 0 c :=
  ⟨le_min hc infDist_nonneg,min_le_left _ _⟩

theorem abs_wave_le (hc : 0 ≤ c) (hs : 0 ≤ s) (x : ℝ) : |wave c s x| ≤ s*c := by
  rw [wave,abs_mul,abs_neg,abs_of_nonneg hs,abs_of_nonneg (clipped_mem_Icc_zero hc x).1]
  exact mul_le_mul_of_nonneg_left (clipped_mem_Icc_zero hc x).2 hs

theorem wave_holder_le (hc : 0 ≤ c) (x y : ℝ) :
    2*|wave c s x-wave c s y|^2 ≤ 2*s^2*c*|x-y| := by
  have h₁ : |clipped c x-clipped c y| ≤ c := by
    have hx := clipped_mem_Icc_zero hc x
    have hy := clipped_mem_Icc_zero hc y
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  have h₂ : |clipped c x-clipped c y| ≤ |x-y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    apply abs_le.mpr
    have hu : infDist x (knots c) ≤ infDist y (knots c) + dist x y :=
      infDist_le_infDist_add_dist
    have hv : infDist y (knots c) ≤ infDist x (knots c) + dist y x :=
      infDist_le_infDist_add_dist
    rw [dist_comm y x,Real.dist_eq] at hv
    rw [Real.dist_eq] at hu
    constructor <;> linarith
  rw [wave,wave,← mul_sub,abs_mul,mul_pow,sq_abs,neg_sq]
  have hh := mul_le_mul h₁ h₂ (abs_nonneg _) hc
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

theorem clipped_eq (hc : 0 < c) {k : ℕ} (hx : x ∈ gap c k) :
    clipped c x = (k+1:ℝ)*c-x := by
  have hh := hx.1
  have hu := hx.2
  unfold clipped
  apply le_antisymm
  · have he : ((k:ℝ)+1)*c ∈ knots c := ⟨k+1,by simp⟩
    refine (min_le_right _ _).trans ((infDist_le_dist_of_mem he).trans ?_)
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hu)]
    linarith
  refine le_min (by linarith) ((le_infDist (Set.range_nonempty _)).mpr ?_)
  rintro _ ⟨j,rfl⟩
  rw [Real.dist_eq]
  rcases le_or_gt j k with he|he
  · refine le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast he : (j:ℝ) ≤ k) hc.le]
  refine le_trans ?_ (neg_le_abs _)
  have hj : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt he
  linarith [mul_le_mul_of_nonneg_right hj hc.le]

end NonparametricBayes.DeepGaussianProcess
