/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.UnsplitIntervals

/-! # Compressing the split positions inside narrow strips
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(iv)–(v), PDF p. 21. The true strips have width
w, grouped into blocks of width c. Move interior endpoints into
the lower half of their own block. Every upper half has no cut.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

def stripCuts (N m : ℕ) (c w : ℝ) :=
  {y : ℝ | ∃ k : ℕ, k < N ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ k*m+j < N*m ∧
    y = k*c + j*w/2}

theorem strip_finite (N m : ℕ) (c w : ℝ) : (stripCuts N m c w).Finite := by
  have he : stripCuts N m c w ⊆
      (fun p : ℕ × ℕ => p.1*c + p.2*w/2) '' (Iio N ×ˢ Iic m) := by
    rintro y ⟨k,hk,j,_,hj,_,rfl⟩
    exact ⟨(k,j),⟨hk,hj⟩,rfl⟩
  exact (((finite_Iio N).prod (finite_Iic m)).image _).subset he

theorem exists_mem_stripCuts_and_abs_sub_le_two {N m : ℕ} {c w : ℝ} (hm : 0 < m) (hw : 0 < w)
    (he : m*w = c)
    (i : ℕ) (hi : 1 ≤ i) (hu : i < N*m) :
    ∃ y ∈ stripCuts N m c w, |(i:ℝ)*w-y| ≤ c/2 := by
  let k := (i-1)/m
  let j := (i-1)%m+1
  have hj : 1 ≤ j := by unfold j;omega
  have hj' : j ≤ m := Nat.mod_lt _ hm
  have hs : k*m+j = i := by
    unfold k j
    have h := Nat.div_add_mod (i-1) m
    rw [Nat.mul_comm m] at h
    omega
  have hk : k < N := by
    by_contra! h
    have := Nat.mul_le_mul_right m h
    omega
  refine ⟨_,⟨k,hk,j,hj,hj',hs.trans_lt hu,rfl⟩,?_⟩
  have hh := (Nat.cast_le (α := ℝ)).mpr hj'
  have h₁ := congrArg (fun n : ℕ => (n:ℝ)) hs
  push_cast at h₁
  rw [← h₁,← he,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hh hw.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hw.le]

theorem strip_blank {N m : ℕ} {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (he : m*w = c)
    {y : ℝ} (hy : y ∈ stripCuts N m c w) (i : ℕ) :
    y ≤ i*c+c/2 ∨ (i+1:ℝ)*c ≤ y := by
  obtain ⟨k,_,j,_,hj,_,rfl⟩ := hy
  rcases le_or_gt k i with h|h
  · left
    have hh := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr h) hc.le
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hj) hw.le]
  right
  have hh : (i:ℝ)+1 ≤ k := by exact_mod_cast show i+1 ≤ k from h
  exact (mul_le_mul_of_nonneg_right hh hc.le).trans (le_add_of_nonneg_right (by positivity))

theorem le_strip {N m : ℕ} {c w s : ℝ} (hc : 0 < c) (hw : 0 < w) (he : m*w = c)
    (hN : N*c = 1) (hs : 0 ≤ s) (x : ℝ) {h : ℝ → ℝ}
    (hh : respects (stripCuts N m c w) h) :
    ENNReal.ofReal (s^2*c^2/512) ≤ ∫⁻ y in Icc (0:ℝ) 1, linearError x s h y := by
  refine le_gap_error hc hs hN _ _ ?_
  intro i _
  let z := (i:ℝ)*c+3*c/4
  refine ⟨h z,fun y hy => hh y z ?_⟩
  intro t ht
  unfold z
  rcases strip_blank hc hw he ht i with h|h
  · exact iff_of_false (by linarith [hy.1]) (by linarith)
  exact iff_of_true (by linarith [hy.2]) (by linarith)

end NonparametricBayes.RegressionTree
