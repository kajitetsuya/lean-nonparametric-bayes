/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DyadicLevels

/-! # Geometric error prices on wavelet blocks
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. A single block probability budget
is spread across all locations at that level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def dyadPrice (d : ℝ) := ∑' r : ℕ, ENNReal.ofReal (dyad r ^ (-d))

theorem dyadPrice_ne_top {d : ℝ} (hd : 0 < d) : dyadPrice d ≠ ∞ := by
  have he (r : ℕ) : dyad r ^ (-d) = ((2:ℝ)^(-d))^r := by
    rw [dyad,← rpow_natCast_mul (by norm_num),← rpow_mul_natCast (by norm_num),mul_comm]
  unfold dyadPrice
  simp_rw [he]
  exact (summable_geometric_of_lt_one (by positivity) (rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (by linarith : -d < 0))).tsum_ofReal_ne_top

theorem tsum_wave_le_dyadPrice (j : ℕ) (v : Wave → ℝ≥0∞) (hz : ∀ i ∈ heads j, v i = 0)
    {c : ℝ≥0∞} {d : ℝ} (h : ∀ r k, v ⟨r+j,k⟩ ≤
      c * ENNReal.ofReal (dyad r ^ (-d)) * ENNReal.ofReal ((dyad (r+j))⁻¹)) :
    (∑' i, v i) ≤ c * dyadPrice d := by
  rw [wave_count_eq j hz,dyadPrice,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r => (Finset.sum_le_sum fun k _ => h r k).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hw : 0 < dyad (r+j) := zero_lt_one.trans_le (dyad_ge _)
  rw [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^(r+j) = dyad (r+j) from rfl,
    mul_inv_cancel₀ hw.ne',ENNReal.ofReal_one,mul_one]

theorem wave_summable : Summable fun i => ((waveFreq i)^2)⁻¹ := by
  let v := fun i => ENNReal.ofReal (((waveFreq i)^2)⁻¹)
  have h : (∑' i, v i) ≤ 1*dyadPrice 1 := by
    refine tsum_wave_le_dyadPrice 0 v (fun i hi => by simp [mem_heads_iff_fst_lt] at hi) ?_
    intro r k
    have hp : 0 < dyad r := zero_lt_one.trans_le (dyad_ge _)
    simp only [v,waveFreq,add_zero,one_mul,rpow_neg_one]
    rw [← ENNReal.ofReal_mul (by positivity),← sq,inv_pow]
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top
    (by rw [one_mul];exact dyadPrice_ne_top zero_lt_one) h)
  have he (i) : 0 ≤ ((waveFreq i)^2)⁻¹ := by positivity
  simpa only [v,ENNReal.toReal_ofReal (he _)] using hs

end NonparametricBayes.HeavyTailedSeries
