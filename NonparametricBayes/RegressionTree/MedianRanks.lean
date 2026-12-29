/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.LeafApproximation

/-! # Exact median splitting in rank coordinates
Jeong and Ročková, arXiv:2008.06620v5, Definitions 9–10 and Theorem 1, PDF pp. 18–21. For an
ordered list of distinct projected split positions, count the two
exterior endpoints as ranks. A node with m slots has m−1 available
cuts. The lower median divides these slots into floor and ceiling
halves. The route returns the right endpoint rank of the leaf.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

def depthOK : ℕ → ℕ → Prop
  | 0,N => 0 < N
  | L+1,N => 2 ≤ N ∧ depthOK L (N/2) ∧ depthOK L (N-N/2)

theorem depth_iff (L N : ℕ) : depthOK L N ↔ 2^L ≤ N := by
  induction L generalizing N with
  | zero => simp [depthOK];omega
  | succ L ih =>
    rw [depthOK,ih,ih,pow_succ]
    have hp : 0 < 2^L := by positivity
    omega

theorem median_rank_eq (N : ℕ) : (N-1+1)/2 = N/2 := by omega

def route : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,N,_ => a+N
  | L+1,a,N,i =>
    if i ≤ a+N/2 then route L a (N/2) i else route L (a+N/2) (N-N/2) i

theorem route_grid_eq (L a s i j : ℕ) (hj : j < 2^L)
    (hl : a+j*s < i) (hu : i ≤ a+(j+1)*s) :
    route L a (2^L*s) i = a+(j+1)*s := by
  induction L generalizing a j with
  | zero =>
    rw [pow_zero] at hj
    have : j = 0 := by omega
    simp [this,route]
  | succ L ih =>
    have he : 2^(L+1)*s = 2^L*s+2^L*s := by rw [pow_succ];ring
    rw [route,he,show (2^L*s+2^L*s)/2 = 2^L*s by omega]
    by_cases h : j < 2^L
    · rw [ite_eq_left (hu.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right s (show j+1 ≤ 2^L from h)) a))]
      exact ih a j h hl hu
    have hh : 2^L ≤ j := le_of_not_gt h
    have hx : a+2^L*s < i := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right s hh) a) hl
    rw [ite_eq_right (not_le.mpr hx),Nat.add_sub_cancel_left]
    rw [pow_succ] at hj
    have h₁ : (a+2^L*s)+(j-2^L)*s = a+j*s := by
      rw [add_assoc,← add_mul,Nat.add_sub_of_le hh]
    have h₂ : (a+2^L*s)+(j-2^L+1)*s = a+(j+1)*s := by
      rw [add_assoc,← add_mul,← add_assoc,Nat.add_sub_of_le hh]
    rw [← h₂]
    exact ih _ _ (by omega) (h₁.trans_lt hl) (hu.trans_eq h₂.symm)

theorem route_eq_add {L a s i : ℕ} (hl : a < i) (hu : i ≤ a+s) :
    route L a (2^L*s) i = a+s := by
  simpa using route_grid_eq L a s i 0 (by positivity) (by simpa) (by simpa)

theorem last_leaf_eq {L a s i : ℕ} (hl : a+(2^L-1)*s < i) (hu : i ≤ a+2^L*s) :
    route L a (2^L*s) i = a+2^L*s := by
  have hp : 0 < 2^L := by positivity
  simpa only [Nat.sub_add_cancel hp] using
    route_grid_eq L a s i (2^L-1) (by omega) hl (by rwa [Nat.sub_add_cancel hp])

end NonparametricBayes.RegressionTree
