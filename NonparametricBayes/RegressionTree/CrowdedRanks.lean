/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.MedianRanks

/-! # A fitted box can lose resolution despite exact true grids
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(ii), PDF p. 21. Three true thirds have m², m,
and m⁴ slots for m = 2^L. The first boundary is omitted and the
second is an available cut. Move the two boundaries outward by
one first-grid spacing. All three fitted boxes reach depth L.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

def thirdGap (m : ℕ) := (1:ℝ)/(3*m^2)

def thirds (m : ℕ) : Set ℝ :=
  {x | (∃ i : ℕ, 1 ≤ i ∧ i < m^2 ∧ x = i*thirdGap m) ∨
       (∃ i : ℕ, 1 ≤ i ∧ i < m ∧ x = 1/3+i/(3*(m:ℝ))) ∨
       (∃ i : ℕ, i < m^4 ∧ x = 2/3+i/(3*(m:ℝ)^4))}

theorem thirdGap_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ thirds m) :
    thirdGap m ≤ |x-1/3| := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz : 0 < (m:ℝ) := by linarith
  have he : (m:ℝ)^2*thirdGap m = 1/3 := by unfold thirdGap;field_simp
  have hh : 0 < thirdGap m := by unfold thirdGap;positivity
  rcases hx with ⟨i,_,hi,rfl⟩|⟨i,hi,_,rfl⟩|⟨i,_,rfl⟩
  · have hu : (i:ℝ)+1 ≤ (m:ℝ)^2 := by exact_mod_cast show i+1 ≤ m^2 from hi
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hu hh.le] :
      thirdGap m ≤ -(i*thirdGap m-1/3)) (neg_le_abs _)
  · have hu : (1:ℝ) ≤ i := by exact_mod_cast hi
    have h : thirdGap m ≤ i/(3*(m:ℝ)) := by
      unfold thirdGap
      exact (one_div_le_one_div_of_le (by positivity) (by nlinarith :
        3*(m:ℝ) ≤ 3*(m:ℝ)^2)).trans (div_le_div_of_nonneg_right hu (by positivity))
    exact le_trans (by linarith) (le_abs_self _)
  · have hu : thirdGap m ≤ 1/3 := by
      exact (le_mul_of_one_le_left hh.le (by nlinarith : 1 ≤ (m:ℝ)^2)).trans_eq he
    exact le_trans (by linarith [show 0 ≤ (i:ℝ)/(3*(m:ℝ)^4) by positivity]) (le_abs_self _)

theorem one_mem_thirds_and_two_mem_thirds {m : ℕ} (hm : 2 ≤ m) :
    1/3-thirdGap m ∈ thirds m ∧ 2/3+thirdGap m ∈ thirds m := by
  have hp : 0 < (m:ℝ) := by positivity
  have hh : 2 ≤ m^2 := by nlinarith
  have hu : m^2 < m^4 := by nlinarith [show (m^2)^2 = m^4 by ring]
  constructor
  · refine .inl ⟨m^2-1,by omega,by omega,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ m^2),Nat.cast_one,Nat.cast_pow,thirdGap]
    field_simp
  refine .inr (.inr ⟨m^2,hu,?_⟩)
  rw [thirdGap,Nat.cast_pow]
  field_simp

theorem three_depths {L : ℕ} (hL : 0 < L) :
    let m := 2^L
    depthOK L (m^2-1) ∧ depthOK L (m+m^2) ∧ depthOK L (m^4-m^2) := by
  intro m
  have hm : 2 ≤ m := by
    simpa [m] using Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have h₁ : m+1 ≤ m^2 := by nlinarith
  have h₂ : m+m^2 ≤ m^4 := by nlinarith [show (m^2)^2 = m^4 by ring]
  simp only [depth_iff]
  change m ≤ m^2-1 ∧ m ≤ m+m^2 ∧ m ≤ m^4-m^2
  omega

theorem middle_leaf_eq (L i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 2^L) :
    route L 0 (2^L+(2^L)^2) i = 2^L+1 := by
  rw [show 2^L+(2^L)^2 = 2^L*(2^L+1) by ring]
  exact route_eq_add (L := L) (s := 2^L+1) (by omega) (by omega) |>.trans (zero_add _)

end NonparametricBayes.RegressionTree
