/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentTests

/-! # Uniform local prior ratios for all good labels
Rousseau and Szabó, arXiv:1609.05067v4, A4(iii), PDF p. 9. The exponent may depend on the oracle multiplier. This proof allows arbitrary real centers and avoids assuming that the entire projected line belongs to the support.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {s r δ M k : ℝ}

theorem abs_start_eq (s r : ℝ) (hs : 0 < s) :
    openUniform {y | s*y ≤ r} = openUniform {y | |s*y| ≤ r} := by
  apply measure_congr
  filter_upwards [show ∀ᵐ y ∂openUniform, y ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
  simp only [abs_of_pos (mul_pos hs hy.1)]

theorem ratio_exponent_le (hk : k ≤ M^2) (hd : δ ∈ Ioc (0:ℝ) 1) :
    δ ≤ exp (((1+M^2)⁻¹*k)*log δ) := by
  have hh : (1+M^2)⁻¹*k ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < 1+M^2)]
    linarith
  exact (exp_log hd.1).symm.trans_le (exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonpos_right hh (log_nonpos hd.1.le hd.2)]))

theorem absolute_ratio_le (hs : 0 < s) (hr : r ≤ s) (hk : k ≤ M^2)
    (hd : δ ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    openUniform {y | |s*y-x| ≤ δ*r} ≤
      ENNReal.ofReal (2*exp (((1+M^2)⁻¹*k)*log δ)) * openUniform {y | |s*y| ≤ r} := by
  rw [← abs_start_eq s r hs]
  exact (scaled_ratio_le hs hr hd.1.le x (Set.Subset.refl _)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (ratio_exponent_le hk hd) zero_le_two)) zero_le)

theorem sqrt_le_stretch {n : ℝ} (hn : 1 ≤ n) (j : ℕ) (hj : (↑(j+1):ℝ) ≤ n) :
    √((↑(j+1):ℝ)/n) ≤ stretch n j := by
  have hp := zero_lt_one.trans_le hn
  exact (sqrt_le_iff.mpr ⟨zero_le_one,by simpa using (div_le_one hp).mpr hj⟩).trans (stretch_ge hn j)

end NonparametricBayes.SieveCoverage
