/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.WalkReflection

/-! # Two exponential bounds for the central binomial ratio
GV (2017), Corollary 12.4, p. 365. Using the final barrier in every denominator
gives sharp exponents without Stirling remainder estimates.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

theorem next_ratio_eq {m k : ℕ} (h : k < m) :
    ratio m (k+1) = ratio m k * (((m:ℝ)-k)/(m+k+1:ℝ)) := by
  have he := congrArg (fun l : ℕ => (l:ℝ)) (Nat.choose_succ_right_eq (2*m) (m+k))
  rw [show 2*m-(m+k) = m-k by omega,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le,
    Nat.cast_add_one,Nat.cast_add] at he
  have hp := central_pos m
  rw [central_eq] at hp
  rw [ratio,ratio,← Nat.add_assoc]
  field_simp
  linarith

theorem local_ratio_bounds {m k H : ℝ} (hk : 0 ≤ k) (hu : k+1 ≤ H) (hh : H ≤ m) :
    exp (-((2*k+1)/(m-H+1))) ≤ (m-k)/(m+k+1) ∧
      (m-k)/(m+k+1) ≤ exp (-((2*k+1)/(m+H))) := by
  have h₁ : 0 < m-k := by linarith
  have h₂ : 0 < m+k+1 := by linarith
  have h₃ : 0 < m-H+1 := by linarith
  have h₄ : 0 < m+H := by linarith
  constructor
  · rw [← le_log_iff_exp_le (by positivity)]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity : 0 < (m-k)/(m+k+1)))
    rw [inv_div,show 1-(m+k+1)/(m-k) = -((2*k+1)/(m-k)) by field_simp;ring]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) h₃ (by linarith))
  refine le_trans ?_ (add_one_le_exp _)
  have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*k+1) h₂ (by linarith : m+k+1 ≤ m+H)
  rw [show (m-k)/(m+k+1) = -((2*k+1)/(m+k+1))+1 by field_simp;ring]
  linarith

theorem fixed_barrier {m H : ℕ} (hh : H ≤ m) (k : ℕ) (hk : k ≤ H) :
    exp (-((k:ℝ)^2/(m-H+1:ℝ))) ≤ ratio m k ∧
      ratio m k ≤ exp (-((k:ℝ)^2/(m+H:ℝ))) := by
  induction k with
  | zero => simp [ratio_zero]
  | succ k ih =>
    have hi := ih (by omega)
    have h := local_ratio_bounds (Nat.cast_nonneg (α := ℝ) k)
      (by exact_mod_cast hk : (k:ℝ)+1 ≤ H) (by exact_mod_cast hh : (H:ℝ) ≤ m)
    rw [next_ratio_eq (by omega)]
    have he (a : ℝ) : exp (-((↑(k+1:ℕ):ℝ)^2/a)) =
        exp (-((k:ℝ)^2/a))*exp (-((2*k+1)/a)) := by
      rw [← exp_add,Nat.cast_add_one]
      congr 1;ring
    rw [he,he]
    exact ⟨mul_le_mul hi.1 h.1 (exp_pos _).le (ratio_nonneg m k),
      mul_le_mul hi.2 h.2 ((exp_pos _).le.trans h.1) (exp_pos _).le⟩

theorem ratio_le_exp (m : ℕ) (k : ℕ) :
    ratio m k ≤ exp (-((k:ℝ)^2/(2*m))) := by
  rcases le_or_gt k m with h|h
  · have ht := (fixed_barrier (le_refl m) k h).2
    simpa only [two_mul] using ht
  rw [ratio_eq_zero h];exact (exp_pos _).le

end NonparametricBayes.SignWalk
