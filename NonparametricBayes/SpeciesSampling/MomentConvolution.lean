/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Analysis.Real.Sqrt

/-! # Convolution families of power series
Used for the last assertion of GV (2017), Proposition 14.35, p. 467. A family of power series, indexed by nonnegative numbers, is multiplicative if the derivative of each member is the index times a fixed series times the member with a shifted index. This replaces the Cauchy–Stieltjes transform and the stable process.
-/
@[expose] public section
noncomputable section
open PowerSeries
namespace NonparametricBayes.MomentConvolution

variable {σ : ℝ} {A : ℝ → PowerSeries ℝ} {g : PowerSeries ℝ}

/-- The product of two members of the family is the member with the sum of the indices. -/
theorem family_mul (hσ : 0 ≤ σ) (h₀ : ∀ M, 0 ≤ M → constantCoeff (A M) = 1) (hd : ∀ M, 0 ≤ M → d⁄dX (A M) = C M*(g*A (M+σ))) {M₁ M₂ : ℝ} (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂) :
    A M₁*A M₂ = A (M₁+M₂) := by
  have key : ∀ n : ℕ, ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → coeff n (A M₁*A M₂) = coeff n (A (M₁+M₂)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M₁ M₂ h₁ h₂
      cases n with
      | zero => simp only [coeff_zero_eq_constantCoeff,map_mul,h₀ _ h₁,h₀ _ h₂,h₀ _ (add_nonneg h₁ h₂),mul_one]
      | succ n =>
        have hg (B D : PowerSeries ℝ) (h : ∀ k ≤ n, coeff k B = coeff k D) : coeff n (g*B) = coeff n (g*D) := by
          rw [coeff_mul,coeff_mul]
          exact Finset.sum_congr rfl fun p hp => by rw [h p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]
        have e₁ : coeff n (g*(A (M₁+σ)*A M₂)) = coeff n (g*A (M₁+M₂+σ)) := by
          refine hg _ _ fun k hk => ?_
          rw [ih k (Nat.lt_succ_of_le hk) _ _ (add_nonneg h₁ hσ) h₂,add_right_comm]
        have e₂ : coeff n (g*(A M₁*A (M₂+σ))) = coeff n (g*A (M₁+M₂+σ)) := by
          refine hg _ _ fun k hk => ?_
          rw [ih k (Nat.lt_succ_of_le hk) _ _ h₁ (add_nonneg h₂ hσ),add_assoc]
        have h₃ : d⁄dX (A M₁*A M₂) = C M₁*(g*(A (M₁+σ)*A M₂))+C M₂*(g*(A M₁*A (M₂+σ))) := by
          rw [Derivation.leibniz,hd _ h₁,hd _ h₂,smul_eq_mul,smul_eq_mul]
          ring
        have h₄ : coeff n (d⁄dX (A M₁*A M₂)) = coeff n (d⁄dX (A (M₁+M₂))) := by
          rw [h₃,hd _ (add_nonneg h₁ h₂),map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,e₁,e₂]
          ring
        rw [coeff_derivative,coeff_derivative] at h₄
        exact mul_right_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0) h₄
  exact PowerSeries.ext fun n => key n _ _ h₁ h₂

/-- The product over a finite set. -/
theorem family_prod (hσ : 0 ≤ σ) (h₀ : ∀ M, 0 ≤ M → constantCoeff (A M) = 1) (hd : ∀ M, 0 ≤ M → d⁄dX (A M) = C M*(g*A (M+σ))) {I : Type*} (s : Finset I) {M : I → ℝ}
    (hM : ∀ i, 0 ≤ M i) : ∏ i ∈ s, A (M i) = A (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,h₀ 0 le_rfl,map_one]
    | succ n =>
      have h := congrArg (coeff n) (hd 0 le_rfl)
      rw [coeff_derivative,map_zero,zero_mul,map_zero] at h
      have h₁ : (n : ℝ)+1 ≠ 0 := by positivity
      rw [(mul_eq_zero.mp h).resolve_right h₁,coeff_one,ite_eq_right n.succ_ne_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,family_mul hσ h₀ hd (hM i) (Finset.sum_nonneg fun j _ => hM j)]

end NonparametricBayes.MomentConvolution
