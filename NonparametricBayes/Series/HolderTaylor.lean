/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HolderTower
public import NonparametricBayes.Series.SplineApproximation

/-! # Hölder remainder on the closed unit interval
GV (2017), Definition C.4, p. 530 and Lemma E.5, p. 551.
Integrate a polynomial approximating the derivative and use
the mean value bound only on the segment joining the two points.
-/
@[expose] public section
noncomputable section
open Set Real
namespace NonparametricBayes
variable {m : ℕ} {β : ℝ} {f : ℝ → ℝ}

def shiftSum (x : ℝ) (a : Fin (m+1) → ℝ) (y : ℝ) :=
  ∑ k, a k*(x-y)^k.val

def shiftPrimitive (c : ℝ) (a : Fin (m+1) → ℝ) : Fin (m+1+1) → ℝ :=
  Fin.cons c (fun k => -a k/(k.val+1:ℝ))

theorem shiftPrimitive_eval (c x : ℝ) (a : Fin (m+1) → ℝ) :
    shiftSum x (shiftPrimitive c a) x = c := by
  simp [shiftSum,shiftPrimitive,Fin.sum_univ_succ]

theorem shiftPrimitive_derivative (c x y : ℝ) (a : Fin (m+1) → ℝ) :
    HasDerivAt (shiftSum x (shiftPrimitive c a)) (shiftSum x a y) y := by
  have he : shiftSum x (shiftPrimitive c a) =
      (fun z => c+∑ k : Fin (m+1), (-a k/(k.val+1:ℝ))*(x-z)^(k.val+1)) := by
    funext z
    simp [shiftSum,shiftPrimitive,Fin.sum_univ_succ]
  rw [he,shiftSum]
  refine HasDerivAt.const_add c (HasDerivAt.fun_sum
    (A := fun k z => (-a k/(k.val+1:ℝ))*(x-z)^(k.val+1)) ?_)
  intro k _
  have h := (((hasDerivAt_id' y).const_sub x).fun_pow (k.val+1)).const_mul
    (-a k/(k.val+1:ℝ))
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at h
  convert h using 1
  field_simp

theorem HolderTower.taylor (h : HolderTower m β f) (hb : 0 < β) :
    ∃ A : ℝ, 0 ≤ A ∧ PolynomialError (Icc 0 1) f m (m+β) A := by
  induction m generalizing f with
  | zero =>
    rw [HolderTower] at h
    obtain ⟨_,A,ha,h⟩ := h
    refine ⟨A,ha,fun x hx => ⟨fun _ => f x,fun y hy => ?_⟩⟩
    simpa using h x hx y hy
  | succ m ih =>
    rw [HolderTower] at h
    obtain ⟨_,g,hg,ht⟩ := h
    obtain ⟨A,ha,he⟩ := ih ht
    refine ⟨A,ha,?_⟩
    intro x hx
    obtain ⟨a,hu⟩ := he x hx
    refine ⟨shiftPrimitive (f x) a,?_⟩
    intro y hy
    let p := shiftSum x (shiftPrimitive (f x) a)
    let q := shiftSum x a
    have hs := uIcc_subset_Icc hx hy
    have hd (z : ℝ) (hz : z ∈ uIcc x y) :
        HasDerivWithinAt (f-p) ((g-q) z) (uIcc x y) z :=
      ((hg z (hs hz)).mono hs).sub (shiftPrimitive_derivative (f x) x z a).hasDerivWithinAt
    have hc (z : ℝ) (hz : z ∈ uIcc x y) :
        ‖(g-q) z‖ ≤ A*|y-x|^(m+β) := by
      rw [Real.norm_eq_abs]
      exact (hu z (hs hz)).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
        (abs_sub_left_of_mem_uIcc hz) (by positivity)) ha)
    have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hc
      left_mem_uIcc right_mem_uIcc
    rw [Pi.sub_apply,Pi.sub_apply,show p x = f x from shiftPrimitive_eval _ _ _,
      sub_self,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hm
    rw [Nat.cast_succ,show (m:ℝ)+1+β = m+β+1 by ring,
      rpow_add_of_nonneg (abs_nonneg _) (by positivity) zero_le_one,rpow_one,← mul_assoc]
    exact hm

theorem PolynomialError.mono {s t : Set ℝ} {α A : ℝ}
    (h : PolynomialError s f m α A) (hs : t ⊆ s) : PolynomialError t f m α A := by
  intro x hx
  obtain ⟨a,ha⟩ := h x (hs hx)
  exact ⟨a,fun y hy => ha y (hs hy)⟩

end NonparametricBayes
