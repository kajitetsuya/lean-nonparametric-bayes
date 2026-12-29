/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Multiplicity of Euclidean balls with centers on a product grid
GV (2017), condition (A2), p. 289, and Example 10.19,
pp. 289–290. A point can belong to at most a constant times
two to the dimension of the balls on a sufficiently fine
fixed grid. The constant can depend on the mesh and radius.
-/
@[expose] public section
noncomputable section
open Real Finset
namespace NonparametricBayes

def gridEntry {m : ℕ} (δ : ℝ) (i : Fin m) := (i.val:ℝ)*δ

theorem le_gridEntry_separated {m : ℕ} {δ : ℝ} (hd : 0 < δ) {i j : Fin m} (h : i ≠ j) :
    δ ≤ |gridEntry δ i-gridEntry δ j| := by
  unfold gridEntry
  rw [← sub_mul,abs_mul,abs_of_pos hd]
  refine le_mul_of_one_le_left hd.le ?_
  rcases lt_or_gt_of_ne h with h|h
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]
  have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
  linarith [le_abs_self ((i.val:ℝ)-j.val)]

def meshPenalty (m : ℕ) (δ : ℝ) := log m / (δ/2)^2

theorem meshPenalty_nonneg {m : ℕ} (hm : 0 < m) (δ : ℝ) :
    0 ≤ meshPenalty m δ :=
  div_nonneg (log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)) (sq_nonneg _)

theorem gridEntry_sum_le {m : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    ∑ i : Fin m, exp (-meshPenalty m δ*(x-gridEntry δ i)^2) ≤ 2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpen := meshPenalty_nonneg hm δ
  have he : ∃ i : Fin m, ∀ j, j ≠ i → δ/2 ≤ |x-gridEntry δ j| := by
    by_cases h : ∃ i : Fin m, |x-gridEntry δ i| < δ/2
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,fun j hj => ?_⟩
      have hh := abs_sub_le (gridEntry δ j) x (gridEntry δ i)
      rw [abs_sub_comm _ x] at hh
      linarith [le_gridEntry_separated hd hj]
    exact ⟨⟨0,hm⟩,fun j _ => le_of_not_gt fun hj => h ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := he
  calc
    _ ≤ ∑ j : Fin m, ((if j = i then 1 else 0) + (m:ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · rw [ite_eq_left hj]
        exact (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpen) (sq_nonneg _))).trans
          (le_add_of_nonneg_right (by positivity))
      rw [ite_eq_right hj,zero_add,← exp_log hp,← exp_neg,exp_le_exp]
      have ht := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (half_pos hd).le (hi j hj) 2) hpen
      rw [sq_abs,show meshPenalty m δ*(δ/2)^2 = log m from
        div_mul_cancel₀ _ (by positivity)] at ht
      linarith
    _ = 2 := by simp [sum_add_distrib,mul_inv_cancel₀ hp.ne',one_add_one_eq_two]

def squareError {j : ℕ} (y x : Fin j → ℝ) := ∑ i, (y i-x i)^2

def gridVector {m j : ℕ} (δ : ℝ) (s : Fin j → Fin m) (k : Fin j) := gridEntry δ (s k)

theorem gridVector_product_le {m j : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ)
    (y : Fin j → ℝ) :
    ∑ s : Fin j → Fin m, exp (-meshPenalty m δ*squareError y (gridVector δ s)) ≤ 2^j := by
  let f := fun k i => exp (-meshPenalty m δ*(y k-gridEntry δ (i : Fin m))^2)
  calc
    _ = ∑ s : Fin j → Fin m, ∏ k, f k (s k) := by
      simp only [f,squareError,gridVector,Finset.mul_sum,exp_sum]
    _ = ∏ k, ∑ i, f k i := (Fintype.prod_sum f).symm
    _ ≤ ∏ _k : Fin j, (2:ℝ) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun k _ => gridEntry_sum_le hm hd (y k))
    _ = _ := by simp

end NonparametricBayes
