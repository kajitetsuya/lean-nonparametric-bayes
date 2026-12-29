/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BinaryEvidence
public import NonparametricBayes.Coverage.SegmentCover

/-! # The ordinary sieve witnesses on the unit segment
Rousseau and Szabó, arXiv:1609.05067v4, Assumptions A0, A1, and A4(i), PDF pp. 8–9. At the truth the data are deterministic, and every ordinary likelihood has constant log loss on truth data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

def oracleScale (n : ℝ) := √(log n/n)

theorem offset_le {n : ℝ} (hn : 1 < n) (hl : 1 ≤ log n) :
    offset n ≤ oracleScale n := by
  have hp := zero_lt_one.trans hn
  unfold oracleScale offset
  apply le_sqrt_of_sq_le
  rw [inv_pow,sq_sqrt hp.le,← one_div]
  exact div_le_div_of_nonneg_right hl hp.le

theorem separation_le_oracleScale {n : ℝ} (hn : 1 < n) (hl : 1 ≤ log n) (b : ℝ) :
    separation (band n) n b origin (center n) ≤ oracleScale n := by
  rw [separation_eq_offset (zero_notMem_band hl)]
  exact offset_le hn hl

theorem first_mass_le {n : ℝ} (hn : 1 < n) :
    ENNReal.ofReal (exp (-log n)) ≤ openUniform (Iic (offset n)) := by
  have hp := zero_lt_one.trans hn
  have hx : 1 ≤ √n := one_le_sqrt.mpr hn.le
  rw [exp_neg,exp_log hp,
      measure_openUniform_Iic_eq (show offset n ≤ 1 from inv_le_one_of_one_le₀ hx)]
  unfold offset
  rw [← one_div,← one_div]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (sqrt_pos.mpr hp) (sqrt_le_self_iff.mpr (.inr hn.le)))

theorem ordinary_log_eq (n s x : ℝ) : -log (ordinary n s x).toReal = n*(s*x)^2 := by
  rw [ordinary,ENNReal.toReal_ofReal (exp_pos _).le,log_exp,neg_neg]

theorem first_log_le {n x : ℝ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hx : x ∈ Icc 0 (offset n)) : -log (ordinary n 1 x).toReal ≤ log n := by
  rw [ordinary_log_eq,one_mul]
  refine le_trans ?_ hl
  have ht := pow_le_pow_left₀ hx.1 hx.2 2
  rw [offset,inv_pow,sq_sqrt hn.le] at ht
  exact (mul_le_mul_of_nonneg_left ht hn.le).trans_eq (mul_inv_cancel₀ hn.ne')

theorem reference_log_le {n s x K : ℝ} (hn : 0 < n) (hK : 0 ≤ K)
    (hx : |s*x| ≤ √(K/n)) : -log (ordinary n s x).toReal ≤ K := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sq_sqrt (div_nonneg hK hn.le)] at ht
  rw [ordinary_log_eq]
  exact (le_div_iff₀' hn).mp ht

end NonparametricBayes.SieveCoverage
