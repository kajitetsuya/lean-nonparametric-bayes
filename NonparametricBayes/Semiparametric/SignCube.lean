/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt

/-! # Means over sign vectors
Ray and van der Vaart, Annals of Statistics 48 (2020), proof of Theorem 1, pp. 14–16 of the PDF. The source multiplies a class of functions by a bounded function and cites a lemma in its supplement. This file is part of a different proof of that step. If the signed sums of a vector are small for most signs, the sum of squares is small. The proof compares the second and fourth moments of a signed sum.
-/
@[expose] public section
noncomputable section
open Set Finset
namespace NonparametricBayes.SignCube

/-- The sign of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The mean over the sign vectors. -/
def mean {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (2^n)⁻¹*∑ e, f e

/-- The signed sum of a vector. -/
def signed {n : ℕ} (e : Fin n → Bool) (v : Fin n → ℝ) : ℝ := ∑ i, sgn (e i)*v i

variable {n : ℕ}

theorem mean_mono {f g : (Fin n → Bool) → ℝ} (h : ∀ e, f e ≤ g e) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h e) (by positivity)

theorem mean_add (f g : (Fin n → Bool) → ℝ) : mean (fun e => f e+g e) = mean f+mean g := by
  simp only [mean,sum_add_distrib,mul_add]

theorem mean_mul (c : ℝ) (f : (Fin n → Bool) → ℝ) : mean (fun e => c*f e) = c*mean f := by
  simp only [mean,← mul_sum]
  ring

theorem mean_const (c : ℝ) : mean (fun _ : Fin n → Bool => c) = c := by
  simp only [mean,sum_const,card_univ,Fintype.card_pi,Fintype.card_bool,prod_const,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

theorem mean_succ (f : (Fin (n+1) → Bool) → ℝ) :
    mean f = (mean (fun e => f (Fin.cons true e))+mean (fun e => f (Fin.cons false e)))/2 := by
  have h : ∑ e, f e = ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
    ((Fin.consEquiv fun _ => Bool).sum_comp f).symm
  rw [mean,h,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [mean,pow_succ]
  field_simp

theorem signed_succ (e : Fin n → Bool) (c : Bool) (v : Fin (n+1) → ℝ) :
    signed (Fin.cons c e) v = sgn c*v 0+signed e fun i => v i.succ := by
  simp only [signed,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem signed_second : ∀ {n : ℕ} (v : Fin n → ℝ), mean (fun e => signed e v^2) = ∑ i, v i^2 := by
  intro n
  induction n with
  | zero =>
    intro v
    simp [mean,signed]
  | succ n ih =>
    intro v
    rw [mean_succ,Fin.sum_univ_succ,← ih,← mean_add]
    simp only [signed_succ]
    rw [← mean_const (n := n) (v 0^2),← mean_add]
    have h (e : Fin n → Bool) : (sgn true*v 0+signed e fun i => v i.succ)^2+(sgn false*v 0+signed e fun i => v i.succ)^2 =
        2*(v 0^2+(signed e fun i => v i.succ)^2) := by
      simp only [sgn]
      norm_num
      ring
    simp only [h,mean_mul]
    ring

theorem signed_fourth : ∀ {n : ℕ} (v : Fin n → ℝ), mean (fun e => signed e v^4) ≤ 3*(∑ i, v i^2)^2 := by
  intro n
  induction n with
  | zero =>
    intro v
    simp [mean,signed]
  | succ n ih =>
    intro v
    have h (e : Fin n → Bool) : (sgn true*v 0+signed e fun i => v i.succ)^4+(sgn false*v 0+signed e fun i => v i.succ)^4 =
        2*(v 0^4+(6*v 0^2*(signed e fun i => v i.succ)^2+(signed e fun i => v i.succ)^4)) := by
      simp only [sgn]
      norm_num
      ring
    rw [mean_succ,Fin.sum_univ_succ,← mean_add]
    simp only [signed_succ,h,mean_mul,mean_add,mean_const,signed_second]
    have h₁ := ih fun i => v i.succ
    have h₂ : 0 ≤ ∑ i : Fin n, v i.succ^2 := sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg (v 0^2)]

/-- The vectors whose signed sums are at most `K` for the signs in `G`. -/
def smallSums (G : Set (Fin n → Bool)) (K : ℝ) : Set (Fin n → ℝ) := {v | ∀ e ∈ G, |signed e v| ≤ K}

/-- If the signed sums are small for most signs, the vector is small. -/
theorem square_bound {G : Set (Fin n → Bool)} [DecidablePred (· ∈ G)] (hG : mean (fun e => if e ∈ G then 0 else 1) ≤ 1/12) {K : ℝ}
    {v : Fin n → ℝ} (hv : v ∈ smallSums G K) : ∑ i, v i^2 ≤ 2*K^2 := by
  set s := ∑ i, v i^2 with hs
  have hs₀ : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  rcases hs₀.eq_or_lt with h|h
  · rw [← h]
    positivity
  have h₁ : mean (fun e => signed e v^2) ≤ mean fun e => K^2+((12*s)⁻¹*signed e v^4+3*s*if e ∈ G then 0 else 1) := by
    refine mean_mono fun e => ?_
    split_ifs with he
    · have h₂ := sq_le_sq' (abs_le.mp (hv e he)).1 (abs_le.mp (hv e he)).2
      have h₃ : 0 ≤ (12*s)⁻¹*signed e v^4 := by positivity
      linarith
    · have h₂ : (12*s)⁻¹*signed e v^4+3*s*1-signed e v^2 = (12*s)⁻¹*(signed e v^2-6*s)^2 := by
        field_simp
        ring
      have h₃ : 0 ≤ (12*s)⁻¹*(signed e v^2-6*s)^2 := by positivity
      nlinarith [sq_nonneg K]
  rw [signed_second,mean_add,mean_add,mean_mul,mean_mul,mean_const,← hs] at h₁
  have h₂ : (12*s)⁻¹*mean (fun e => signed e v^4) ≤ s/4 := by
    refine (mul_le_mul_of_nonneg_left (signed_fourth v) (by positivity)).trans_eq ?_
    rw [← hs]
    field_simp
    norm_num
  nlinarith

end NonparametricBayes.SignCube
