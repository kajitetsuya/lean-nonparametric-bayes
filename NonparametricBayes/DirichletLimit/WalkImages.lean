/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FreeWalk

/-! # The method of images for two absorbing barriers
GV (2017), Corollary 12.4, p. 365. Use finite alternating sums. After cancellation
at the right barrier only one free count remains. A finite speed
bound makes that remainder zero.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

def shift (b : ℤ) (j : ℕ) := 2*((j:ℤ)+1)*b

def images (b : ℤ) (m n : ℕ) (z : ℤ) :=
  free n z + ∑ j ∈ Finset.range m, (-1:ℝ)^(j+1)*
    (free n (z+shift b j)+free n (z-shift b j))

theorem images_succ (b z : ℤ) (m n : ℕ) :
    images b (m+1) n z = images b m n z + (-1:ℝ)^(m+1)*
      (free n (z+shift b m)+free n (z-shift b m)) := by
  rw [images,images,Finset.sum_range_succ,add_assoc]

theorem images_symm (b z : ℤ) (m n : ℕ) : images b m n (-z) = images b m n z := by
  unfold images
  rw [free_symm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -z+shift b j = -(z-shift b j) by ring,
    show -z-shift b j = -(z+shift b j) by ring,free_symm,free_symm,add_comm (free n (z-shift b j))]

theorem images_eq_neg (b : ℤ) (m n : ℕ) :
    images b m n b = (-1:ℝ)^m * free n ((2*(m:ℤ)+1)*b) := by
  induction m with
  | zero => simp [images]
  | succ m ih =>
    rw [images_succ,ih,show b-shift b m = -((2*(m:ℤ)+1)*b) by unfold shift;ring,
      free_symm,show b+shift b m = (2*↑(m+1:ℕ)+1)*b by unfold shift;push_cast;ring,
      pow_succ]
    ring

theorem images_step_eq (b z : ℤ) (m n : ℕ) :
    images b m (n+1) z = images b m n (z+1)+images b m n (z-1) := by
  induction m with
  | zero => simp [images,free_step_eq]
  | succ m ih =>
    rw [images_succ,images_succ b (z+1),images_succ b (z-1),ih,
      free_step_eq n (z+shift b m),free_step_eq n (z-shift b m)]
    rw [show z+shift b m+1 = z+1+shift b m by omega,
      show z+shift b m-1 = z-1+shift b m by omega,
      show z-shift b m+1 = z+1-shift b m by omega,
      show z-shift b m-1 = z-1-shift b m by omega]
    ring

theorem images_eq_free {b z : ℤ} (hz : z ∈ Ioo (-b) b) (m : ℕ) :
    images b m 0 z = free 0 z := by
  have hp : 0 < b := by linarith [hz.1,hz.2]
  rw [images,Finset.sum_eq_zero,add_zero]
  intro j _
  have he : 2*b ≤ shift b j := by
    unfold shift
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) j) hp.le]
  rw [free_eq_zero _ _ (.inl (by push_cast;linarith [hz.1])),
    free_eq_zero _ _ (.inr (by push_cast;linarith [hz.2])),zero_add,mul_zero]

theorem killed_eq_images {b : ℤ} (hb : 0 < b) {m n : ℕ} (hm : n ≤ m)
    {z : ℤ} (hz : z ∈ Icc (-b) b) :
    killed (Ioo (-b) b) n z = images b m n z := by
  have boundary (k : ℕ) (hk : k ≤ m) (z : ℤ) (he : z = -b ∨ z = b) :
      killed (Ioo (-b) b) k z = images b m k z := by
    rw [killed_eq_zero (show z ∉ Ioo (-b) b from fun h => by
      have h₁ := h.1;have h₂ := h.2;omega)]
    have h : (k:ℤ) < (2*(m:ℤ)+1)*b := by
      have h₁ : (k:ℤ) ≤ m := by exact_mod_cast hk
      nlinarith [show 1 ≤ b by omega,Nat.cast_nonneg (α := ℤ) m]
    have hv : images b m k b = 0 := by rw [images_eq_neg,free_eq_zero _ _ (.inl h),mul_zero]
    rcases he with rfl|rfl
    · rw [images_symm,hv]
    rw [hv]
  induction n generalizing z with
  | zero =>
    by_cases h : z = -b ∨ z = b
    · exact boundary _ hm _ h
    have hu : z ∈ Ioo (-b) b := by have h₁ := hz.1;have h₂ := hz.2;constructor <;> omega
    rw [killed_zero hu,images_eq_free hu,free_zero]
  | succ n ih =>
    by_cases h : z = -b ∨ z = b
    · exact boundary _ hm _ h
    have hu : z ∈ Ioo (-b) b := by have h₁ := hz.1;have h₂ := hz.2;constructor <;> omega
    have h₁ := hu.1
    have h₂ := hu.2
    rw [killed_step_eq hu,images_step_eq,
        ih (by omega) (show z+1 ∈ Icc (-b) b by constructor <;> omega),
      ih (by omega) (show z-1 ∈ Icc (-b) b by constructor <;> omega)]

end NonparametricBayes.SignWalk
