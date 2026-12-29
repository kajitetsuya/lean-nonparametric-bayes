/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.OrbitAverage
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Data thresholds and ordered prefixes with and without ties
GV (2017), Example 12.3 and Corollary 12.4, p. 365. Sorting ties gives the
inclusion for arbitrary data. Reverse inclusion uses injectivity.
These lemmas also apply to nonbinary bootstrap weights.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

variable {n : ℕ} {x : Fin n → ℝ}

def rangeSum (x w : Fin n → ℝ) (t : ℝ) := ∑ i, if x i ≤ t then w i else 0
def partialSum (w : Fin n → ℝ) (k : ℕ) := ∑ i : Fin n, if i.val < k then w i else 0

theorem exists_threshold_prefix (hx : Monotone x) (t : ℝ) :
    ∃ k ≤ n, ∀ i, x i ≤ t ↔ i.val < k := by
  let T := Finset.univ.filter (fun i => x i ≤ t)
  by_cases ht : T.Nonempty
  · let i := T.max' ht
    have hi : x i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem T ht)).2
    refine ⟨i.val+1,i.isLt,fun j => ?_⟩
    constructor
    · intro h
      have hj : j ≤ i := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact Nat.lt_succ_of_le hj
    exact fun h => (hx (show j ≤ i from Nat.le_of_lt_succ h)).trans hi
  exact ⟨0,Nat.zero_le _,fun i =>
    ⟨fun h => (ht ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).elim,
      fun h => (Nat.not_lt_zero _ h).elim⟩⟩

theorem exists_prefix_threshold_iff (hx : StrictMono x) (k : ℕ) (hk : k ≤ n) :
    ∃ t : ℝ, ∀ i, x i ≤ t ↔ i.val < k := by
  cases k with
  | zero =>
    by_cases hn : 0 < n
    · let j : Fin n := ⟨0,hn⟩
      refine ⟨x j-1,fun i => ?_⟩
      have he := hx.monotone (show j ≤ i from Nat.zero_le _)
      exact iff_of_false (by linarith) (Nat.not_lt_zero _)
    exact ⟨0,fun i => (hn (Nat.zero_lt_of_lt i.isLt)).elim⟩
  | succ k =>
    let j : Fin n := ⟨k,hk⟩
    exact ⟨x j,fun i => hx.le_iff_le.trans (show i.val ≤ k ↔ i.val < k+1 from
      Nat.lt_succ_iff.symm)⟩

theorem exists_rangeSum_eq_partialSum (x w : Fin n → ℝ) (t : ℝ) :
    ∃ k ≤ n, rangeSum x w t = partialSum (w ∘ Tuple.sort x) k := by
  obtain ⟨k,hk,he⟩ := exists_threshold_prefix (Tuple.monotone_sort x) t
  refine ⟨k,hk,?_⟩
  rw [rangeSum,← Equiv.sum_comp (Tuple.sort x)]
  exact Finset.sum_congr rfl fun i _ => if_congr (he i) rfl rfl

theorem rank_range (hx : Function.Injective x) (w : Fin n → ℝ) :
    Set.range (rangeSum x w) =
      partialSum (w ∘ Tuple.sort x) '' Set.Iic n := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk,he⟩ := exists_rangeSum_eq_partialSum x w t
    exact ⟨k,hk,he.symm⟩
  rintro _ ⟨k,hk,rfl⟩
  have hs := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  obtain ⟨t,he⟩ := exists_prefix_threshold_iff hs k hk
  refine ⟨t,?_⟩
  rw [rangeSum,← Equiv.sum_comp (Tuple.sort x)]
  exact Finset.sum_congr rfl fun i _ => if_congr (he i) rfl rfl

end NonparametricBayes.SignWalk
