/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Expansion of the logistic log-likelihood
Ray and van der Vaart, Annals of Statistics 48 (2020), proof of Theorem 1, (5.2), p. 15 of the PDF. The log-likelihood of a binary response in its logit has a quadratic expansion with a cubic remainder that is uniform in the logit.
-/
@[expose] public section
noncomputable section
open Real Set
namespace NonparametricBayes

/-- A quadratic expansion with a cubic remainder when the second derivative is Lipschitz with constant one. -/
theorem cubic_remainder_le {f f₁ f₂ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x y, |f₂ x-f₂ y| ≤ |x-y|) (x s : ℝ) : |f (x+s)-f x-s*f₁ x-s^2/2*f₂ x| ≤ |s|^3 := by
  have hs : ∀ u ∈ Icc (-|s|) |s|, |u| ≤ |s| := fun u hu => abs_le.mpr hu
  have h₀ : (0:ℝ) ∈ Icc (-|s|) |s| := ⟨neg_nonpos.mpr (abs_nonneg s),abs_nonneg s⟩
  have hx (u : ℝ) : HasDerivAt (fun u => x+u) 1 u := (hasDerivAt_id u).const_add x
  have key : ∀ u ∈ Icc (-|s|) |s|, |f₁ (x+u)-f₁ x-u*f₂ x| ≤ |s|^2 := by
    intro u hu
    have hd (z : ℝ) : HasDerivAt (fun u => f₁ (x+u)-f₁ x-u*f₂ x) (f₂ (x+z)-f₂ x) z := by
      have h := (((h₂ (x+z)).comp z (hx z)).sub_const (f₁ x)).sub ((hasDerivAt_id z).mul_const (f₂ x))
      rw [mul_one,one_mul] at h
      exact h
    have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |s|) (fun z _ => (hd z).hasDerivWithinAt)
      (fun z hz => by
        rw [norm_eq_abs]
        refine (h₃ _ _).trans ?_
        rw [add_sub_cancel_left]
        exact hs z hz) h₀ hu
    simp only [add_zero,sub_self,zero_mul,sub_zero,norm_eq_abs] at h
    refine h.trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hs u hu) (abs_nonneg s)
  have hd (z : ℝ) : HasDerivAt (fun u => f (x+u)-f x-u*f₁ x-u^2/2*f₂ x) (f₁ (x+z)-f₁ x-z*f₂ x) z := by
    have h := ((((h₁ (x+z)).comp z (hx z)).sub_const (f x)).sub ((hasDerivAt_id z).mul_const (f₁ x))).sub
      ((((hasDerivAt_id z).pow 2).div_const 2).mul_const (f₂ x))
    refine h.congr_deriv ?_
    simp only [id_eq,Nat.cast_ofNat]
    ring
  have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |s|^2) (fun z _ => (hd z).hasDerivWithinAt)
    (fun z hz => key z hz) h₀ (show s ∈ Icc (-|s|) |s| from ⟨neg_abs_le s,le_abs_self s⟩)
  simp only [add_zero,sub_self,zero_mul,sub_zero,norm_eq_abs] at h
  norm_num at h
  calc _ ≤ |s|^2*|s| := by simpa using h
    _ = _ := by ring

/-- The log-likelihood of a binary response with logit `x`. -/
def logitScore (y : Bool) (x : ℝ) : ℝ := (if y then x else 0)-log (1+exp x)

theorem exp_logitScore_eq (y : Bool) (x : ℝ) : exp (logitScore y x) =
    if y then sigmoid x else 1-sigmoid x := by
  have h : 0 < 1+exp x := by positivity
  have e : sigmoid x = exp x/(1+exp x) := by
    rw [sigmoid_def,exp_neg]
    field_simp
    ring
  rw [logitScore,exp_sub,exp_log h]
  cases y
  · simp only [Bool.false_eq_true,ite_false,exp_zero,e]
    field_simp
    ring
  · simp only [ite_true,e]

theorem hasDerivAt_logitScore (y : Bool) (x : ℝ) : HasDerivAt (logitScore y) ((if y then 1 else 0)-sigmoid x) x := by
  have h : 0 < 1+exp x := by positivity
  have h₁ : HasDerivAt (fun x => if y then x else 0) (if y then (1:ℝ) else 0) x := by
    cases y
    · simpa using hasDerivAt_const x (0:ℝ)
    · exact hasDerivAt_id x
  have h₂ := ((hasDerivAt_exp x).const_add 1).log h.ne'
  have e : sigmoid x = exp x/(1+exp x) := by
    rw [sigmoid_def,exp_neg]
    field_simp
    ring
  rw [e]
  exact h₁.sub h₂

theorem abs_sigmoid_le_abs_sub (x y : ℝ) : |sigmoid x*(1-sigmoid x)-sigmoid y*(1-sigmoid y)| ≤
    |x-y| := by
  have hd (z : ℝ) : HasDerivAt (fun x => sigmoid x*(1-sigmoid x)) (sigmoid z*(1-sigmoid z)*(1-2*sigmoid z)) z := by
    have h := (hasDerivAt_sigmoid z).mul ((hasDerivAt_sigmoid z).const_sub 1)
    refine h.congr_deriv ?_
    ring
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (fun z _ => (hd z).hasDerivWithinAt)
    (fun z _ => by
      have h₁ := sigmoid_pos z
      have h₂ := sigmoid_lt_one z
      rw [norm_eq_abs,abs_mul]
      have h₃ : |sigmoid z*(1-sigmoid z)| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      have h₄ : |1-2*sigmoid z| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      exact (mul_le_mul h₃ h₄ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) (mem_univ y) (mem_univ x)
  simpa [norm_eq_abs] using h

/-- The expansion of the log-likelihood ratio for a shift of the logit. -/
theorem abs_logitScore_le_abs_pow (y : Bool) (x s : ℝ) :
    |logitScore y x-logitScore y (x-s)-s*((if y then 1 else 0)-sigmoid x)-s^2/2*(sigmoid x*(1-sigmoid x))| ≤ |s|^3 := by
  have h := cubic_remainder_le (f₂ := fun x => -(sigmoid x*(1-sigmoid x))) (hasDerivAt_logitScore y)
    (fun x => (hasDerivAt_sigmoid x).const_sub _) (fun x z => by
      rw [neg_sub_neg,abs_sub_comm]
      exact abs_sigmoid_le_abs_sub x z) x (-s)
  rw [abs_neg,← abs_neg] at h
  refine (le_of_eq (congrArg _ ?_)).trans h
  rw [← sub_eq_add_neg]
  ring

end NonparametricBayes
