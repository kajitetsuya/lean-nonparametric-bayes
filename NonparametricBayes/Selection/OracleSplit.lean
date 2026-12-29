/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveLimit

/-! # Numerical margins for the oracle split
GV (2017), Theorem 10.3, pp. 273–274. The complexity
comparison is made on the larger of a model's own scale and
the target scale. The proof works with weak model membership
at the threshold and real, possibly nonintegral multipliers.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes

def oracleScale (H ε x : ℝ) := max (√H*ε) x

def priorScaleAt (H ε x : ℝ) := if √H*ε < x then x else ε

def oracleMargin (K L M H E : ℝ) :=
  min (K*M^2-E-1) ((K-2*L)*M^2*H-3) / 2

variable {K L M H E D ε x : ℝ}

theorem oracleMargin_pos (hE : 0 ≤ E) (hD : 2 < D)
    (hK : E+1 < K*M^2/D^2) (hL : 3 < M^2*H*(K-2*L)) :
    0 < oracleMargin K L M H E := by
  have hd : 1 < D^2 := by nlinarith
  have he := (lt_div_iff₀ (zero_lt_one.trans hd)).mp hK
  apply half_pos
  apply lt_min
  · linarith [mul_lt_mul_of_pos_left hd (by positivity : 0 < E+1)]
  linarith

theorem sq_le_oracleScale_sq (hH : 1 ≤ H) (hε : 0 < ε) (x : ℝ) :
    ε^2 ≤ H*ε^2 ∧ H*ε^2 ≤ (oracleScale H ε x)^2 := by
  have hh := zero_le_one.trans hH
  refine ⟨le_mul_of_one_le_left (sq_nonneg _) hH,?_⟩
  have ht := pow_le_pow_left₀ (show 0 ≤ √H*ε by positivity) (le_max_left _ x) 2
  rwa [mul_pow,sq_sqrt hh] at ht

theorem priorScaleAt_pos_and_priorScaleAt_le_oracleScale (hH : 1 ≤ H) (hε : 0 < ε) (hx : 0 < x) :
    0 < priorScaleAt H ε x ∧ priorScaleAt H ε x ≤ oracleScale H ε x := by
  rw [priorScaleAt,oracleScale]
  split
  · exact ⟨hx,le_max_right _ _⟩
  exact ⟨hε,(le_mul_of_one_le_left hε.le (one_le_sqrt.mpr hH)).trans (le_max_left _ _)⟩

theorem sq_le_sq_oracleScale (n : ℕ) (hH : 1 ≤ H) (hε : 0 < ε)
    (hr : 0 < oracleMargin K L M H E)
    {F : ℝ} (hF : F*x^2 ≤ E*(oracleScale H ε x)^2) :
    F*(n*x^2) + n*ε^2 + 2*(oracleMargin K L M H E*(n*ε^2)) ≤
      n*K*(M*oracleScale H ε x)^2 := by
  have ht := (sq_le_oracleScale_sq hH hε x).1.trans (sq_le_oracleScale_sq hH hε x).2
  have hv : 2*oracleMargin K L M H E ≤ K*M^2-E-1 := by
    unfold oracleMargin
    linarith [min_le_left (K*M^2-E-1) ((K-2*L)*M^2*H-3)]
  have hs : F*x^2+ε^2+2*oracleMargin K L M H E*ε^2 ≤ K*M^2*(oracleScale H ε x)^2 := by
    linarith [mul_le_mul_of_nonneg_left ht hr.le,
      mul_le_mul_of_nonneg_right hv (sq_nonneg (oracleScale H ε x))]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

theorem oracle_miss_margin_le (n : ℕ) (hH : 1 ≤ H) (hε : 0 < ε)
    (hr : 0 < oracleMargin K L M H E) (x : ℝ) :
    3*(n*ε^2)+2*(oracleMargin K L M H E*(n*ε^2)) ≤
      (n*K-2*(n*L))*(M*oracleScale H ε x)^2 := by
  have ht := (sq_le_oracleScale_sq hH hε x).2
  have hv : 2*oracleMargin K L M H E ≤ (K-2*L)*M^2*H-3 := by
    unfold oracleMargin
    linarith [min_le_right (K*M^2-E-1) ((K-2*L)*M^2*H-3)]
  have hh : 0 ≤ (K-2*L)*M^2 := nonneg_of_mul_nonneg_left
    (by linarith : 0 ≤ (K-2*L)*M^2*H) (zero_lt_one.trans_le hH)
  have hs : 3*ε^2+2*oracleMargin K L M H E*ε^2 ≤
      (K-2*L)*M^2*(oracleScale H ε x)^2 := by
    linarith [mul_le_mul_of_nonneg_left ht hh,mul_le_mul_of_nonneg_right hv (sq_nonneg ε)]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end NonparametricBayes
