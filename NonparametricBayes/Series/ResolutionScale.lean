/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoefficientCells
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Resolution of a polynomially regular series
GV (2017), Theorem 10.21, (10.26), and (10.32), p. 291.
The common base U dominates J, M, and n/ε. Polynomial
dependence on these factors costs only a constant times log U.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes

def seriesBase (J n : ℕ) (M ε : ℝ) := (J:ℝ)*M*n/ε

def functionWidth (a c : ℝ) (U : ℝ) := U^(-((c+2)/a))

def coefficientWidth (a c k : ℝ) (U : ℝ) := U^(-(k+1))*functionWidth a c U

variable {U a c k M ε : ℝ} {J n j : ℕ}

theorem seriesBase_bounds (hJ : 3 ≤ J) (hn : 1 ≤ n) (hm : 1 ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) :
    J ≤ seriesBase J n M ε ∧ M ≤ seriesBase J n M ε ∧
    n/ε ≤ seriesBase J n M ε ∧ (n:ℝ) ≤ seriesBase J n M ε := by
  have h₁ : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 1 ≤ (n:ℝ)/ε := (one_le_div he).mpr (he'.trans h₂)
  rw [seriesBase,mul_div_assoc]
  have hs := one_le_mul_of_one_le_of_one_le h₁ hm
  have ht := le_mul_of_one_le_right (zero_le_one.trans hs) hv
  have hr := le_mul_of_one_le_left (zero_le_one.trans hv) hs
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans h₁) hm).trans ht,
    (le_mul_of_one_le_left (zero_le_one.trans hm) h₁).trans ht,hr,
    (le_div_self (zero_le_one.trans h₂) he he').trans hr⟩

theorem coefficientWidth_pos (h : 0 < U) (a c k : ℝ) :
    0 < coefficientWidth a c k U := by unfold coefficientWidth functionWidth;positivity

theorem rpow_le_functionWidth (hu : 1 ≤ U) (hj : (J:ℝ) ≤ U) (hk : 0 ≤ k)
    (a c : ℝ) :
    (J:ℝ)^k * (√(J:ℝ)*coefficientWidth a c k U) ≤ functionWidth a c U := by
  have hp := zero_lt_one.trans_le hu
  have hs : √(J:ℝ) ≤ U := sqrt_le_iff.mpr ⟨hp.le,hj.trans (by nlinarith)⟩
  have hw := coefficientWidth_pos hp a c k
  calc
    _ ≤ U^k * (U*coefficientWidth a c k U) :=
      mul_le_mul (rpow_le_rpow (by positivity) hj hk)
        (mul_le_mul_of_nonneg_right hs hw.le) (by positivity) (by positivity)
    _ = _ := by
      rw [coefficientWidth,← mul_assoc,← mul_assoc,← rpow_add_one hp.ne',rpow_neg hp.le,
        mul_inv_cancel₀ (by positivity),one_mul]

theorem rpow_mul_functionWidth_le (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n)
    (he : 0 < ε) (h₁ : (n:ℝ) ≤ U) (h₂ : n/ε ≤ U) :
    (n:ℝ)^c*(functionWidth a c U)^a ≤ ε/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := hn'.trans_le h₁
  rw [functionWidth,← rpow_mul hp.le,neg_mul,div_mul_cancel₀ _ ha.ne',rpow_neg hp.le,
    rpow_add hp,rpow_two,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hn']
  have hi := (div_le_iff₀ he).mp h₂
  calc
    _ ≤ U^c*U := mul_le_mul (rpow_le_rpow hn'.le h₁ hc) h₁ hn'.le (by positivity)
    _ ≤ ε*(U^c*U^2) := by
      have ht : 1 ≤ U*ε := by
        have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
        exact hh.trans hi
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ U^c*U)]

end NonparametricBayes
