/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TrimmedRate

/-! # The additive cost of corruption and clean weight errors
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1–2. The three terms on the squared scale are the
witness price, the contamination fraction times the squared cap,
and the squared local weight variation times the noise window.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

def budget (n m : ℕ) (e T b : ℝ) := n*e^2+m*T^2+n*b^2

def coefficient (D : ℝ) := 3+2*D^2

theorem coefficient_ge (D : ℝ) : 3 ≤ coefficient D := by unfold coefficient; nlinarith [sq_nonneg D]

theorem budget_ge (n m : ℕ) (e T b : ℝ) : n*e^2 ≤ budget n m e T b := by
  unfold budget
  linarith [show 0 ≤ (m:ℝ)*T^2 by positivity,show 0 ≤ (n:ℝ)*b^2 by positivity]

theorem budget_positive {n : ℕ} (hn : 0 < n) (m : ℕ) {e : ℝ} (he : 0 < e) (T b : ℝ) :
    0 < budget n m e T b := lt_of_lt_of_le (by positivity) (budget_ge _ _ _ _ _)

variable {n m k : ℕ} {T b e D F h B c p r : ℝ}

theorem evidenceCost_le_coefficient (hk : k ≤ m) (hh : h = D*e)
    (hf : 0 ≤ F) (hh' : 0 ≤ h) (hs : F+h ≤ T) (hb : 0 ≤ B) (ht : B ≤ T) :
    evidenceCost n k T F h B b ≤ coefficient D * budget n m e T b := by
  have hp := hh'.trans (by linarith : h ≤ T)
  have hu : bill T F h B ≤ 3*T^2 := by
    have h₁ := mul_le_mul (show h ≤ T by linarith) ht hb hp
    have h₂ := pow_le_pow_left₀ (add_nonneg hf hh') hs 2
    unfold bill
    linarith
  have hv := (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  rw [hh] at hv
  rw [evidenceCost,hh,coefficient,budget]
  linarith [show 0 ≤ D^2*(m:ℝ)*T^2 by positivity,
    show 0 ≤ D^2*(n:ℝ)*b^2 by positivity,
    show 0 ≤ (n:ℝ)*e^2 by positivity,show 0 ≤ (n:ℝ)*b^2 by positivity]

theorem le_budget (hk : k ≤ m) (hp : 0 ≤ p) (ht : p ≤ T^2) :
    k*p ≤ budget n m e T b := by
  have hh := mul_le_mul (Nat.cast_le.mpr hk) ht hp (Nat.cast_nonneg _)
  unfold budget
  linarith [show 0 ≤ (n:ℝ)*e^2 by positivity,show 0 ≤ (n:ℝ)*b^2 by positivity]

theorem inlier_budget_le (hk : k ≤ m) (hp : 0 ≤ p) (ht : p ≤ T^2) (hc : 0 < c)
    (h : (5*coefficient D+1+2/c)*budget n m e T b ≤ c/4*r) :
    5*(coefficient D * budget n m e T b)+k*p+n*(2*b^2/c) ≤ c/4*r := by
  have hu : n*b^2 ≤ budget n m e T b := by
    unfold budget;exact le_add_of_nonneg_left (by positivity)
  have hs : n*(2*b^2/c) = (2/c)*(n*b^2) := by ring
  linarith [le_budget (n := n) (e := e) (b := b) hk hp ht,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/c)]

theorem mask_price_le (hn : 0 < n) : n*exp (-log n) ≤ 1 := by
  rw [exp_neg,exp_log (by positivity),mul_inv_cancel₀ (by positivity)]

end NonparametricBayes.RobustRegression
