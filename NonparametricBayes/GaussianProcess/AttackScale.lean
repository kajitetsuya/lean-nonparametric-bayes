/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.WeakFailure

/-! # Fixed multipliers in the original response units
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2. Use the nominal budget m even if fewer
pairs are actually changed. D is the inverse noise standard
deviation. Neither the number of changes nor the cutoffs need
to be estimated from the observed sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

def squaredRate (n m : ℕ) (e T d : ℝ) := e^2+(m:ℝ)/n*T^2+d^2
def scaleMax (D : ℝ) := max 1 (D^2)

theorem budget_le_scaleMax {n m : ℕ} (hn : 0 < n) (e T d D : ℝ) :
    budget n m e (D*T) (D*d) ≤ scaleMax D*(n*squaredRate n m e T d) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  have he : n*squaredRate n m e T d = n*e^2+m*T^2+n*d^2 := by
    unfold squaredRate
    field_simp
  rw [he,budget]
  have h₁ : 1 ≤ scaleMax D := le_max_left _ _
  have h₂ : D^2 ≤ scaleMax D := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n:ℝ)*e^2),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (m:ℝ)*T^2+(n:ℝ)*d^2)]

variable {n m : ℕ} {e T d D M η p c : ℝ}

theorem coefficient_mul_budget_le_card (hn : 0 < n) {J : Finset (Fin n)} (hj : J.card ≤ m)
    (hη : (m:ℝ) ≤ η*n) (hp : 0 ≤ p) (ht : p ≤ (D*T)^2)
    (hM : 0 ≤ M) (hm : (5*coefficient D+1)*scaleMax D ≤ M*(1-η)) :
    5*(coefficient D*budget n m e (D*T) 0)+J.card*p ≤
      ((Jᶜ).card:ℝ)*(M*squaredRate n m e T 0) := by
  have hr : 0 ≤ squaredRate n m e T 0 := by unfold squaredRate;positivity
  have h₁ := budget_le_scaleMax (m := m) hn e T 0 D
  rw [mul_zero] at h₁
  have h₂ := le_budget (n := n) (e := e) (b := 0) hj hp ht
  have h₃ := (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 5*coefficient D+1 by linarith [coefficient_ge D]))
  have h₄ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (n:ℝ)*squaredRate n m e T 0 by positivity)
  have hh : (J.card:ℝ)+(Jᶜ).card = n :=
    by exact_mod_cast (Finset.card_add_card_compl J).trans (Fintype.card_fin n)
  have hu : (1-η)*n ≤ ((Jᶜ).card:ℝ) := by
    linarith [(Nat.cast_le.mpr hj : (J.card:ℝ) ≤ m)]
  linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hM hr)]

theorem scaled_inlier_le (hn : 0 < n) {k : ℕ} (hk : k ≤ m)
    (hη : (m:ℝ) ≤ η*n) (hp : 0 ≤ p) (ht : p ≤ (D*T)^2)
    (hc : 0 < c) (hM : 0 ≤ M)
    (hm : (5*coefficient D+1+2/c)*scaleMax D ≤ c/4*D^2*M*(1-η))
    {r : ℝ} (hr : D^2*((n:ℝ)-m)*M*squaredRate n m e T d ≤ r) :
    5*(coefficient D*budget n m e (D*T) (D*d))+k*p+n*(2*(D*d)^2/c) ≤ c/4*r := by
  apply inlier_budget_le hk hp ht hc
  have h₁ := budget_le_scaleMax (m := m) hn e T d D
  have h₂ : 0 ≤ squaredRate n m e T d := by unfold squaredRate;positivity
  have h₃ : 0 ≤ 5*coefficient D+1+2/c :=
    add_nonneg (by linarith [coefficient_ge D]) (by positivity)
  have h₄ : (1-η)*n ≤ (n:ℝ)-m := by linarith
  linarith [mul_le_mul_of_nonneg_left h₁ h₃,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg n) h₂),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ c/4*D^2*M*squaredRate n m e T d),
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ c/4)]

end NonparametricBayes.RobustRegression
