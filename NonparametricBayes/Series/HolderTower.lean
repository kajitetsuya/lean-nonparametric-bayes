/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The one-dimensional Hölder scale
GV (2017), Definition C.4, p. 530. Write α=m+β with 0<β≤1.
For integer α this uses a Lipschitz derivative of order α−1.
The recursive witnesses use one-sided derivatives at endpoints.
-/
@[expose] public section
open Set Real
namespace NonparametricBayes

def HolderBound (f : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ L

/-- The function `f` is bounded on `[0, 1]` and has `m` successive derivatives, the last of which
is Hölder continuous of order `β`. -/
def HolderTower : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, β, f => HolderBound f ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f y-f x| ≤ A*|y-x|^β
  | m+1, β, f => HolderBound f ∧ ∃ g : ℝ → ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x) ∧ HolderTower m β g

variable {f g : ℝ → ℝ} {β : ℝ} {m : ℕ}

theorem HolderTower.holderBound_bounded (hf : HolderTower m β f) : HolderBound f := by
  cases m <;> rw [HolderTower] at hf <;> exact hf.1

theorem HolderBound.add (hf : HolderBound f) (hg : HolderBound g) : HolderBound (f+g) := by
  obtain ⟨L,hl,hf⟩ := hf
  obtain ⟨M,hm,hg⟩ := hg
  exact ⟨L+M,add_nonneg hl hm,fun x hx =>
    (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))⟩

theorem HolderBound.mul (hf : HolderBound f) (hg : HolderBound g) : HolderBound (f*g) := by
  obtain ⟨L,hl,hf⟩ := hf
  obtain ⟨M,hm,hg⟩ := hg
  refine ⟨L*M,mul_nonneg hl hm,fun x hx => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) hl

theorem HolderTower.lower (hf : HolderTower (m+1) β f) (hb : β ≤ 1) :
    HolderTower m β f := by
  induction m generalizing f with
  | zero =>
    rw [HolderTower] at hf
    obtain ⟨hL,g,hg,hg'⟩ := hf
    obtain ⟨M,hM,hm⟩ := hg'.holderBound_bounded
    rw [HolderTower]
    refine ⟨hL,M,hM,?_⟩
    intro x hx y hy
    have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun z hz => by rw [Real.norm_eq_abs];exact hm z hz) hx hy
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hM)
    have hd : |y-x| ≤ 1 := by rw [abs_le];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) hd hb
      (fun _ he => (one_ne_zero he).elim)
  | succ m ih =>
    rw [HolderTower] at hf ⊢
    obtain ⟨hl,g,hg,ht⟩ := hf
    exact ⟨hl,g,hg,ih ht⟩

theorem HolderTower.add (hf : HolderTower m β f) (hg : HolderTower m β g) :
    HolderTower m β (f+g) := by
  have hl := hf.holderBound_bounded.add hg.holderBound_bounded
  induction m generalizing f g with
  | zero =>
    rw [HolderTower] at hf hg ⊢
    obtain ⟨_,A,ha,h⟩ := hf
    obtain ⟨_,B,hb,h'⟩ := hg
    refine ⟨hl,A+B,add_nonneg ha hb,?_⟩
    intro x hx y hy
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx y hy) (h' x hx y hy))
  | succ m ih =>
    rw [HolderTower] at hf hg ⊢
    obtain ⟨_,u,hu,hu'⟩ := hf
    obtain ⟨_,v,hv,hv'⟩ := hg
    exact ⟨hl,u+v,fun x hx => (hu x hx).add (hv x hx),
        ih hu' hv' (hu'.holderBound_bounded.add hv'.holderBound_bounded)⟩

theorem HolderTower.mul (hf : HolderTower m β f) (hg : HolderTower m β g) (hb : β ≤ 1) :
    HolderTower m β (f*g) := by
  induction m generalizing f g with
  | zero =>
    have hl := hf.holderBound_bounded.mul hg.holderBound_bounded
    rw [HolderTower] at hf hg ⊢
    obtain ⟨⟨L,hL,hf⟩,A,ha,h⟩ := hf
    obtain ⟨⟨M,hM,hg⟩,B,hB,h'⟩ := hg
    refine ⟨hl,A*M+L*B,by positivity,?_⟩
    intro x hx y hy
    have he : (f*g) y-(f*g) x = (f y-f x)*g y+f x*(g y-g x) := by
      simp only [Pi.mul_apply];ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (h x hx y hy) (hg y hy) (abs_nonneg _) (by positivity))
      (mul_le_mul (hf x hx) (h' x hx y hy) (abs_nonneg _) hL)).trans_eq (by ring)
  | succ m ih =>
    have hl := hf.holderBound_bounded.mul hg.holderBound_bounded
    have hf' := hf.lower hb
    have hg' := hg.lower hb
    rw [HolderTower] at hf hg ⊢
    obtain ⟨_,u,hu,hu'⟩ := hf
    obtain ⟨_,v,hv,hv'⟩ := hg
    exact ⟨hl,u*g+f*v,fun x hx => (hu x hx).mul (hv x hx),(ih hu' hg').add (ih hf' hv')⟩

end NonparametricBayes
