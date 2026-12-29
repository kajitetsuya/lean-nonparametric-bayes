/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith

/-! # Deficit from a constant majorant on the unit interval
GV (2017), Lemma B.5(iv)–(v), pp. 520–521. This argument works for
any convex function whose endpoints lie below the majorant.
-/
@[expose] public section
open Set
namespace NonparametricBayes
variable {f : ℝ → ℝ} {C t : ℝ}

theorem unit_majorant_le (hf : ConvexOn ℝ (Icc 0 1) f)
    (h0 : f 0 ≤ C) (h1 : f 1 ≤ C) (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ C := by
  have h := hf.2 (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero] at h
  linarith [mul_le_mul_of_nonneg_left h1 ht.1,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2)]

theorem convex_deficit_bounds (hf : ConvexOn ℝ (Icc 0 1) f)
    (h0 : f 0 ≤ C) (h1 : f 1 ≤ C) (ht : t ∈ Icc (0:ℝ) 1) :
    min t (1-t) * (2*(C-f (1/2))) ≤ C-f t ∧ C-f t ≤ 2*(C-f (1/2)) := by
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  constructor
  · rcases le_total t (1-t) with h|h
    · rw [min_eq_left h]
      have hu : 0 ≤ 1-2*t := by linarith
      have hc := hf.2 hm (left_mem_Icc.mpr zero_le_one)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1) hu (by ring)
      simp only [smul_eq_mul,mul_zero,add_zero,show 2*t*(1/2) = t by ring] at hc
      linarith [mul_le_mul_of_nonneg_left h0 hu]
    rw [min_eq_right h]
    have hu : 0 ≤ 2*t-1 := by linarith
    have hc := hf.2 hm (right_mem_Icc.mpr zero_le_one)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.1) hu (by ring)
    simp only [smul_eq_mul,mul_one,show 2*(1-t)*(1/2)+(2*t-1) = t by ring] at hc
    linarith [mul_le_mul_of_nonneg_left h1 hu]
  · have hc := hf.2 ht hs hm.1 hm.1 (by norm_num)
    simp only [smul_eq_mul,show 1/2*t+1/2*(1-t) = 1/2 by ring] at hc
    linarith [unit_majorant_le hf h0 h1 hs]

end NonparametricBayes
