/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # First crossing and geometric bias comparisons
Rousseau and Szabó, arXiv:1609.05067v4, Lemma 1, PDF pp. 7 and 69. Only positive labels are used. The unit penalty is an arbitrary positive scalar, typically log(n)/n.
-/
@[expose] public section
noncomputable section
open Real Set Filter
namespace NonparametricBayes.SieveCoverage

open scoped Topology
variable {b : ℕ → ℝ} {R k₀ K : ℕ} {τ v : ℝ}

def crossing (b : ℕ → ℝ) (v : ℝ) (K : ℕ) :=
  0 < K ∧ b K ≤ K*v ∧ ∀ j, 0 < j → j < K → j*v < b j

def geometric (b : ℕ → ℝ) (R k₀ K : ℕ) (τ : ℝ) :=
  ∀ j, k₀ ≤ j → j ≤ K → b (R*j) ≤ τ*b j

theorem before_crossing_lt (h : crossing b v K) (hg : geometric b R k₀ K τ)
    (hv : 0 < v) (hR : 1 < R) (ht : τ ≤ 1) (hk : 0 < k₀)
    (j : ℕ) (hj : k₀ ≤ j) (hj' : j < K) :
    (K:ℝ)*v < R*b j := by
  have hi := hk.trans_le hj
  have hp := h.2.2 j hi hj'
  have hu : 0 < (R:ℝ) := by positivity
  by_cases he : K ≤ R*j
  · calc
      _ ≤ ((R:ℝ)*j)*v := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hv.le
      _ < _ := by rw [mul_assoc];exact mul_lt_mul_of_pos_left hp hu
  have hx := show j < R*j by nlinarith
  have hh := before_crossing_lt h hg hv hR ht hk (R*j) (hj.trans hx.le) (lt_of_not_ge he)
  have hb := (hg j hj hj'.le).trans
    (mul_le_of_le_one_left (le_trans (by positivity) hp.le) ht)
  exact hh.trans_le (mul_le_mul_of_nonneg_left hb hu.le)
termination_by K-j
decreasing_by omega

theorem lt_iterated (h : crossing b v K) (hg : geometric b R k₀ K τ)
    (hv : 0 < v) (hR : 1 < R) (ht : τ ∈ Ioo (0:ℝ) 1) (hk : 0 < k₀)
    (m j : ℕ) (hj : k₀ ≤ j) (hj' : R^m*j < K) :
    (K:ℝ)*v < R*τ^m*b j := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero,one_mul] at hj'
    simpa using before_crossing_lt h hg hv hR ht.2.le hk j hj hj'
  | succ m ih =>
    have hx := show j < R*j by nlinarith
    rw [pow_succ,mul_assoc] at hj'
    have hh := ih (R*j) (hj.trans hx.le) hj'
    have h₁ := hx.trans_le (Nat.le_mul_of_pos_left (R*j) (by positivity : 0 < R^m))
    have he := hg j hj (h₁.trans hj').le
    have ht' := ht.1
    refine hh.trans_le ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)*τ^m)).trans_eq (by ring)

end NonparametricBayes.SieveCoverage
