/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DiagonalDesign

/-! # An explicit variance lower bound on the active block
Rosa, arXiv:2512.20503v1, Theorem 1. The loss weight and true conditional variance enter
multiplicatively in the contribution of the fitted mean. This
allows two different mechanisms for exceeding the proposed rate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram

def dispersion (V count precision noise : ℝ) :=
  V/(count+V*precision) + count*noise/(count+V*precision)^2

def unitCost (V : ℝ) := 1/(288*(2+6*V)^2)
def signalPrice (m : ℕ) := log m / (m:ℝ)^4

variable {m : ℕ} {V : ℝ}

theorem unitCost_pos (hv : 0 < V) : 0 < unitCost V := by unfold unitCost;positivity

theorem middle_log_le (hm : 1 < m) (i : Fin m) : log m ≤ log (scale (block m i)) := by
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  exact log_le_log (by linarith) ((show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith).trans (block_bounds i).1)

theorem middle_product (hm : 1 < m) (i : Fin m) :
    log m / scale (block m i) ≤ mass (block m i)*log (scale (block m i)) ∧
    log m / scale (block m i) ≤ (mass (block m i)*log (scale (block m i)))*1 := by
  have h := div_le_div_of_nonneg_right (middle_log_le hm i) (scale_pos (block m i)).le
  simpa [mass,div_eq_mul_inv,mul_comm] using h

theorem unitCost_mul_signalPrice_le_dispersion (hv : 0 < V) (hm : 1 < m) (i : Fin m)
    {w r c : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hp : log m / scale (block m i) ≤ w*r)
    (hc : (m:ℝ)^2/12 ≤ c) (hu : c ≤ 2*(m:ℝ)^2) :
    4*unitCost V*signalPrice m ≤ w*dispersion V c (scale (block m i)) r := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hl := log_pos hm'
  have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
  let D := c + V*scale (block m i)
  have hd : 0 < D := add_pos hc' (mul_pos hv (scale_pos _))
  have he : D ≤ (2+6*V)*(m:ℝ)^2 := by
    unfold D
    linarith [mul_le_mul_of_nonneg_left (block_bounds i).2 hv.le]
  have hj : log m/(6*(m:ℝ)^2) ≤ w*r :=
    (div_le_div_of_nonneg_left hl.le (scale_pos _) (block_bounds i).2).trans hp
  have hh : log m/72 ≤ c*(w*r) := by
    refine le_trans ?_ (mul_le_mul hc hj (by positivity) hc'.le)
    apply le_of_eq
    field_simp
    norm_num
  have h₂ := (div_le_div_of_nonneg_right hh (sq_nonneg ((2+6*V)*(m:ℝ)^2))).trans
    (div_le_div_of_nonneg_left (mul_nonneg hc'.le (mul_nonneg hw.le hr))
      (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le he 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg hv.le hd.le)) hw.le :
      w*(c*r/D^2) ≤ w*dispersion V c (scale (block m i)) r)
  refine le_trans ?_ (h₂.trans_eq (by ring))
  unfold unitCost signalPrice
  apply le_of_eq
  field_simp;ring

end NonparametricBayes.RidgeRegression
