/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FieldLinear

/-! # Brownian bridge covariance on integer grids
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Gluing two equal blocks adds one independent Gaussian contrast.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

abbrev Rank (n : ℕ) := Fin (n+1)

def grid (n : ℕ) (i j : Rank n) :=
  (min i.val j.val:ℕ) - (i.val:ℝ)*j.val/n

variable {n : ℕ}

def leftRank (k : Rank (n+n)) : Rank n := ⟨min k.val n,by omega⟩
def rightRank (k : Rank (n+n)) : Rank n := ⟨k.val-n,by omega⟩
def tent (k : Rank (n+n)) :=
  ((leftRank k).val - ((rightRank k).val:ℝ)) / √(2*(n:ℝ))

theorem grid_symm (n : ℕ) (i j : Rank n) : grid n i j = grid n j i := by
  rw [grid,grid,min_comm,mul_comm]

theorem grid_add_ordered (hn : 0 < n) (i j : Rank (n+n)) (hij : i.val ≤ j.val) :
    grid n (leftRank i) (leftRank j) + grid n (rightRank i) (rightRank j) +
      tent i * tent j = grid (n+n) i j := by
  have h₁ : (leftRank i).val ≤ (leftRank j).val := by simp only [leftRank];omega
  have h₂ : (rightRank i).val ≤ (rightRank j).val := by simp only [rightRank];omega
  unfold grid tent
  rw [min_eq_left h₁,min_eq_left h₂,min_eq_left hij,div_mul_div_comm,← sq,
    sq_sqrt (by positivity),Nat.cast_add]
  simp only [leftRank,rightRank]
  rcases le_total j.val n with hj|hj
  · rw [min_eq_left (hij.trans hj),min_eq_left hj,Nat.sub_eq_zero_of_le (hij.trans hj),
      Nat.sub_eq_zero_of_le hj,Nat.cast_zero]
    field_simp
    ring
  rw [min_eq_right hj,Nat.cast_sub hj]
  rcases le_total i.val n with hi|hi
  · rw [min_eq_left hi,Nat.sub_eq_zero_of_le hi,Nat.cast_zero]
    field_simp
    ring
  rw [min_eq_right hi,Nat.cast_sub hi]
  field_simp
  ring

theorem grid_add (hn : 0 < n) (i j : Rank (n+n)) :
    grid n (leftRank i) (leftRank j) + grid n (rightRank i) (rightRank j) +
      tent i * tent j = grid (n+n) i j := by
  rcases le_total i.val j.val with h|h
  · exact grid_add_ordered hn i j h
  rw [grid_symm n (leftRank i),grid_symm n (rightRank i),mul_comm,grid_symm (n+n) i]
  exact grid_add_ordered hn j i h

theorem tent_left (hn : 0 < n) (k : Rank (n+n)) (hk : k.val ≤ n) :
    tent k = ((k.val:ℝ)/n)*(√(2*(n:ℝ))/2) := by
  simp only [tent,leftRank,rightRank,min_eq_left hk,Nat.sub_eq_zero_of_le hk,Nat.cast_zero,sub_zero]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem tent_right (hn : 0 < n) (k : Rank (n+n)) (hk : n ≤ k.val) :
    tent k = (1-((rightRank k).val:ℝ)/n)*(√(2*(n:ℝ))/2) := by
  simp only [tent,leftRank,min_eq_right hk]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

end NonparametricBayes.KieferCoupling
