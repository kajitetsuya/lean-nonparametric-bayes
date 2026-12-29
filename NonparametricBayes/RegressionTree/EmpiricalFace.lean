/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.MedianRanks

/-! # Zero Hausdorff error can still misroute observed points
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(iii), PDF p. 21 and Appendix A.1, pp. 40–43.
The true cut gives the face to the right. The unique matching
split at the very same location gives it to the left. The net is
the set of all interior ranks of a uniform grid of 4·2^L slots.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

def faceTruth (x : ℝ) := if x < 1/2 then (0:ℝ) else 1

def knot (L i : ℕ) : ℝ := i/(4*(2:ℝ)^L)

def fitted (L i : ℕ) :=
  if i ≤ 2*2^L then route L 0 (2*2^L) i
  else route L (2*2^L) (2*2^L) i

def empiricalSquare (L : ℕ) (a : ℕ → ℝ) :=
  (∑ i ∈ Finset.Ico 1 (4*2^L), (faceTruth (knot L i)-a (fitted L i))^2) /
    ((4:ℝ)*2^L-1)

theorem knot_strictMono (L) : StrictMono (knot L) := fun i j h =>
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

theorem knot_half (L) : knot L (2*2^L) = 1/2 := by
  unfold knot
  push_cast
  field_simp
  norm_num

theorem abs_knot_eq_zero_iff (L i) : |knot L i-1/2| = 0 ↔ i = 2*2^L := by
  rw [abs_eq_zero,sub_eq_zero,← knot_half L]
  exact (knot_strictMono L).injective.eq_iff

theorem regular_halves (L : ℕ) : depthOK L (2*2^L) ∧
    ∀ i j : ℕ, j = i+2 → knot L j-knot L i = 1/2 * ((2:ℝ)^L)⁻¹ := by
  refine ⟨(depth_iff _ _).mpr (by omega),?_⟩
  rintro i _ rfl
  unfold knot
  push_cast
  ring

theorem pair_fitted_eq (L : ℕ) : fitted L (2*2^L-1) = fitted L (2*2^L) := by
  have hp : 0 < 2^L := by positivity
  have he : 2^L*2 = 2*2^L := mul_comm _ _
  have hh : (2^L-1)*2 = 2*2^L-2 := by omega
  have h (i) (hl : 2*2^L-2 < i) (hu : i ≤ 2*2^L) : fitted L i = 2*2^L := by
    rw [fitted,ite_eq_left hu]
    simpa only [he,zero_add] using last_leaf_eq (L := L) (a := 0) (s := 2) (i := i)
      (by omega) (by omega)
  exact (h _ (by omega) (by omega)).trans (h _ (by omega) le_rfl).symm

theorem le_face (L : ℕ) (a : ℕ → ℝ) :
    1/2 ≤ ((4:ℝ)*2^L-1)*empiricalSquare L a := by
  have hp : 0 < 2^L := by positivity
  let j : ℕ := 2*2^L
  let A := Finset.Ico 1 (4*2^L)
  let G := fun i => (faceTruth (knot L i)-a (fitted L i))^2
  have he : ({j-1,j} : Finset ℕ) ⊆ A := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    unfold A
    rw [Finset.mem_Ico]
    unfold j at *
    omega
  have hq : 1 ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
  rw [empiricalSquare,mul_div_cancel₀ _ (by linarith)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := G) he (fun _ _ _ => sq_nonneg _))
  have hj : j-1 ≠ j := by unfold j;omega
  have ht : knot L (j-1) < 1/2 := by
    rw [← knot_half L]
    exact knot_strictMono L (by unfold j;omega)
  rw [Finset.sum_pair hj]
  unfold G faceTruth
  rw [ite_eq_left ht,show knot L j = 1/2 from knot_half L,
    ite_eq_right (lt_irrefl _),show fitted L (j-1) = fitted L j from pair_fitted_eq L]
  nlinarith [sq_nonneg (a (fitted L j)-1/2)]

theorem eventually_sq_lt_empiricalSquare (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ a : ℕ → ℝ, (C*((2:ℝ)^L)⁻¹)^2 < empiricalSquare L a := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (8*C^2))] with L h
  intro a
  have hu : 1 ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (4:ℝ)*2^L-1)
  refine lt_of_lt_of_le ?_ (le_face L a)
  rw [mul_pow,inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < (2:ℝ)^L),sq_nonneg C]

end NonparametricBayes.RegressionTree
