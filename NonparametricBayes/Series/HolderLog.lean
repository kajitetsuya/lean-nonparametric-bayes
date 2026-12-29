/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HolderTower
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smoothness of the log density
GV (2017), Definition C.4, p. 530, and Theorem 9.1, p. 234.
A positive lower bound preserves the entire Hölder scale
under reciprocals and logarithms on the closed interval.
-/
@[expose] public section
open Set Real
namespace NonparametricBayes
variable {f : ℝ → ℝ} {β b : ℝ} {m : ℕ}

theorem HolderTower.neg (h : HolderTower m β f) : HolderTower m β (-f) := by
  induction m generalizing f with
  | zero =>
    rw [HolderTower] at h ⊢
    obtain ⟨⟨L,hL,hl⟩,A,hA,ha⟩ := h
    refine ⟨⟨L,hL,fun x hx => ?_⟩,A,hA,?_⟩
    · simpa only [Pi.neg_apply,abs_neg] using hl x hx
    intro x hx y hy
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact ha x hx y hy
  | succ m ih =>
    rw [HolderTower] at h ⊢
    obtain ⟨⟨L,hL,hl⟩,g,hg,hg'⟩ := h
    refine ⟨⟨L,hL,fun x hx => ?_⟩,-g,fun x hx => (hg x hx).neg,ih hg'⟩
    simpa only [Pi.neg_apply,abs_neg] using hl x hx

theorem HolderTower.inv (h : HolderTower m β f) (hβ : β ≤ 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, b ≤ f x) : HolderTower m β (f⁻¹) := by
  have hl : HolderBound f⁻¹ := by
    refine ⟨b⁻¹,by positivity,fun x hx => ?_⟩
    rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (hb.trans_le (hf x hx)))]
    exact inv_anti₀ hb (hf x hx)
  induction m with
  | zero =>
    rw [HolderTower] at h ⊢
    obtain ⟨_,A,hA,ha⟩ := h
    refine ⟨hl,A/b^2,by positivity,?_⟩
    intro x hx y hy
    have px := hb.trans_le (hf x hx)
    have py := hb.trans_le (hf y hy)
    rw [Pi.inv_apply,Pi.inv_apply,show (f y)⁻¹-(f x)⁻¹ = (f x-f y)/(f x*f y) by
      field_simp,abs_div,abs_sub_comm,abs_of_pos (mul_pos px py),div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (ha x hx y hy) (by positivity)
      (by rw [pow_two]; exact mul_le_mul (hf x hx) (hf y hy) hb.le px.le)
  | succ m ih =>
    have hi := ih (h.lower hβ)
    rw [HolderTower] at h ⊢
    obtain ⟨_,g,hg,hg'⟩ := h
    refine ⟨hl,(-g)*f⁻¹*f⁻¹,?_,(hg'.neg.mul hi hβ).mul hi hβ⟩
    intro x hx
    simpa only [Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,div_eq_mul_inv,mul_inv_rev,pow_two,mul_assoc]
      using (hg x hx).inv (hb.trans_le (hf x hx)).ne'

theorem abs_log_sub_le_of_lower_bound {x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |log y-log x| ≤ b⁻¹*|y-x| := by
  have hd (z : ℝ) (hz : z ∈ Ici b) : HasDerivWithinAt log z⁻¹ (Ici b) z :=
    (hasDerivAt_log (hb.trans_le hz).ne').hasDerivWithinAt
  have he (z : ℝ) (hz : z ∈ Ici b) : ‖z⁻¹‖ ≤ b⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb.trans_le hz))]
    exact inv_anti₀ hb hz
  simpa only [Real.norm_eq_abs] using
    (convex_Ici b).norm_image_sub_le_of_norm_hasDerivWithin_le hd he hx hy

theorem HolderTower.log (h : HolderTower m β f) (hβ : β ≤ 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, b ≤ f x) : HolderTower m β (fun x => Real.log (f x)) := by
  have hl : HolderBound (fun x => Real.log (f x)) := by
    obtain ⟨L,_,hL⟩ := h.holderBound_bounded
    refine ⟨|Real.log b|+|Real.log L|,by positivity,?_⟩
    intro x hx
    have he := Real.log_le_log hb (hf x hx)
    have he' := Real.log_le_log (hb.trans_le (hf x hx)) ((le_abs_self _).trans (hL x hx))
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log b),le_abs_self (Real.log L),
      abs_nonneg (Real.log b),abs_nonneg (Real.log L)]
  cases m with
  | zero =>
    rw [HolderTower] at h ⊢
    obtain ⟨_,A,hA,ha⟩ := h
    refine ⟨hl,b⁻¹*A,by positivity,?_⟩
    intro x hx y hy
    rw [mul_assoc]
    exact (abs_log_sub_le_of_lower_bound hb (hf x hx) (hf y hy)).trans
      (mul_le_mul_of_nonneg_left (ha x hx y hy) (inv_pos.mpr hb).le)
  | succ m =>
    have hi := (h.lower hβ).inv hβ hb hf
    rw [HolderTower] at h ⊢
    obtain ⟨_,g,hg,hg'⟩ := h
    refine ⟨hl,g*f⁻¹,?_,hg'.mul hi hβ⟩
    intro x hx
    simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using
      (hg x hx).log (hb.trans_le (hf x hx)).ne'

end NonparametricBayes
