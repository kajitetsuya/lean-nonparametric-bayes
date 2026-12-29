/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SelectedInformation

/-! # A direct comparison of squared bias with score information
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12 and proof pp. 19–26. The signal contribution has a representation with no division by the truth. It remains valid on zero-energy blocks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t : Seq} {n a p B : ℝ}

def bias (k t : Seq) (n a : ℝ) (i : ℕ) :=
  -(1-multiplier k n a i)*t i

theorem one_sub_multiplier_eq_multiplier (h : mild k p B) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    1-multiplier k n a i = multiplier k n a i * (precision k a i/n) := by
  have hx := precision_pos h.ne_zero a i
  rw [multiplier_eq h.ne_zero hn]
  field_simp
  ring

theorem signal_factor_eq (h : mild k p B) (hn : 0 < n) (a : ℝ) (t : Seq) (i : ℕ) :
    (precision k a i/n)*signal k t n i^2 = (freq i)^(1+2*a)*t i^2 := by
  have hh := h.ne_zero i
  rw [precision,signal,mul_pow,mul_pow,sq_sqrt hn.le]
  field_simp

theorem info_eq (h : mild k p B) (hn : 0 < n) (a : ℝ) (t : Seq) (i : ℕ) :
    info k t n a i = log (freq i)*(freq i)^(1+2*a)*(multiplier k n a i*t i)^2 := by
  rw [info,logWidth,width,shrink_eq h.ne_zero hn,one_sub_multiplier_eq_multiplier h hn]
  calc
    _ = log (freq i)*multiplier k n a i^2*((precision k a i/n)*signal k t n i^2) := by ring
    _ = _ := by rw [signal_factor_eq h hn];ring

theorem bias_eq (h : mild k p B) (hn : 0 < n) (a : ℝ) (t : Seq) (i : ℕ) :
    bias k t n a i^2 =
      (precision k a i/n)^2*(multiplier k n a i*t i)^2 := by
  rw [bias,one_sub_multiplier_eq_multiplier h hn]
  ring

theorem bias_sq_le (h : mild k p B) (hn : 0 < n) (a : ℝ) (t : Seq) (i : ℕ) :
    bias k t n a i^2 ≤ t i^2 := by
  obtain ⟨hx,hy⟩ := h.multiplier_mem_Ioc_zero hn a i
  rw [bias,mul_pow,neg_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

theorem freq_log_le {x N : ℝ} (hx : 2 ≤ x) (hn : x ≤ N) :
    x*log N ≤ 3*N*log x := by
  have hu : 0 < x := by linarith
  have hv := hu.trans_le hn
  have he := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at he
  have hl : 1/2 ≤ log x := by linarith [one_div_le_one_div_of_le zero_lt_two hx,
    show 1/x = x⁻¹ from one_div _]
  have hh := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at hh
  have ht := mul_le_mul_of_nonneg_right hh hu.le
  simp only [sub_mul,div_mul_cancel₀ _ hu.ne'] at ht
  nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ log x by linarith),
    mul_le_mul_of_nonneg_left hl hv.le]

end NonparametricBayes.AdaptiveCredibleBall
