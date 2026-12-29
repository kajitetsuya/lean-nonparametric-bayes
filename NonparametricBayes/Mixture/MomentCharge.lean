/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Paying for sign defects with relative moments
GV (2017), (9.10), p. 241, and Lemma 9.11, pp. 243–244.
Each perturbation of size s^a can be bounded by an arbitrary
fraction of p plus a charge of order s^b at moment exponent b/a.
The application uses b=2β.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes

def momentCharge (p δ b a v : ℝ) : ℝ := (δ*p)*((v/p)/δ)^(b/a)

theorem momentCharge_nonneg {p δ b a v : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ) (hv : 0 ≤ v) :
    0 ≤ momentCharge p δ b a v := by unfold momentCharge;positivity

theorem rpow_mul_le_add_momentCharge {p δ b a v s : ℝ} (hp : 0 < p) (hd : 0 < δ)
    (ha : 0 < a) (hab : a ≤ b) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    s^a*v ≤ δ*p+s^b*momentCharge p δ b a v := by
  let y := s^a*((v/p)/δ)
  have hy : 0 ≤ y := by unfold y; positivity
  have he : s^a*v = δ*p*y := by unfold y; field_simp
  have hh : y ≤ 1+y^(b/a) := by
    rcases le_total y 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hq : 1 ≤ b/a := (one_le_div ha).mpr hab
    have h₁ := rpow_le_rpow_of_exponent_le h hq
    rw [rpow_one] at h₁
    exact h₁.trans (le_add_of_nonneg_left zero_le_one)
  have ht : y^(b/a) = s^b*((v/p)/δ)^(b/a) := by
    unfold y
    rw [mul_rpow (by positivity : 0 ≤ s^a) (by positivity),
      ← rpow_mul hs,mul_div_cancel₀ _ ha.ne']
  rw [he,momentCharge]
  exact (mul_le_mul_of_nonneg_left hh (mul_pos hd hp).le).trans_eq (by rw [ht];ring)

variable {I : Type*} [Fintype I]

def totalCharge (p η b : ℝ) (a v : I → ℝ) :=
  ∑ i, momentCharge p (η/(Fintype.card I+1:ℝ)) b (a i) (v i)

theorem sum_rpow_mul_le_add_totalCharge {p η b s : ℝ} {a v : I → ℝ}
    (hp : 0 < p) (hη : 0 < η) (hs : 0 ≤ s)
    (ha : ∀ i, 0 < a i ∧ a i ≤ b) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, s^(a i)*v i ≤ η*p+s^b*totalCharge p η b a v := by
  let δ := η/(Fintype.card I+1:ℝ)
  have hd : 0 < δ := by unfold δ;positivity
  have hh : (Fintype.card I : ℝ)*δ ≤ η := by
    rw [show δ = η/(Fintype.card I+1:ℝ) by rfl,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith
  have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    rpow_mul_le_add_momentCharge hp hd (ha i).1 (ha i).2 (hv i) hs
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← mul_assoc] at hx
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_right hh hp.le) le_rfl)

theorem mul_le_rpow_mul_totalCharge {p η b s : ℝ} {a v : I → ℝ}
    (hp : 0 < p) (hη : 0 < η) (hs : 0 ≤ s)
    (ha : ∀ i, 0 < a i ∧ a i ≤ b) (hv : ∀ i, 0 ≤ v i)
    (he : p ≤ ∑ i, s^(a i)*v i) :
    (1-η)*p ≤ s^b*totalCharge p η b a v := by
  linarith [sum_rpow_mul_le_add_totalCharge hp hη hs ha hv]

end NonparametricBayes
