/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SequenceCharges

/-! # A common envelope for all frequencies
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. A logarithmic envelope yields
summable Gaussian error over any frequency array with summable
inverse square weights. Multiplicity is encoded in the index set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def noiseLevel (n k : ℝ) := log n + log k

theorem noiseLevel_le {n k : ℝ} (hn : 4 ≤ log n) (hk : 1 ≤ k) :
    1 ≤ noiseLevel n k ∧ noiseCost (noiseLevel n k) ≤
      ENNReal.ofReal (2*exp (-log n))*ENNReal.ofReal ((k^2)⁻¹) := by
  have h := log_nonneg hk
  unfold noiseLevel
  refine ⟨by linarith,?_⟩
  have he : -(log n + log k)^2/2 ≤ -log n + -(log k+log k) := by
    nlinarith [mul_nonneg h (sub_nonneg.mpr hn),sq_nonneg (log k)]
  rw [noiseCost,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr he).trans_eq ?_) (by norm_num)
  rw [exp_add,exp_neg (log k+log k),exp_add,exp_log (by linarith : 0 < k),sq]

theorem tendsto_tsum_noiseCost {I : Type*} (k : I → ℝ) (hk : ∀ i, 1 ≤ k i)
    (hs : Summable fun i => ((k i)^2)⁻¹) :
    Tendsto (fun n : ℕ => ∑' i, noiseCost (noiseLevel n (k i))) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun n : ℕ => ENNReal.ofReal (2*exp (-log n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2)
  have hu := ENNReal.Tendsto.mul hh (Or.inr hs.tsum_ofReal_lt_top.ne) tendsto_const_nhds
    (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually (eventually_ge_atTop 4)] with n hn
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => (noiseLevel_le hn (hk i)).2

theorem high_noise_le {n k J d : ℝ} (hn : 1 ≤ log n)
    (hj : 0 < J) (hb : J ≤ n) (hk : J ≤ k) (hd : 0 < d) :
    noiseLevel n k ≤ (2+d⁻¹)*log n*(k/J)^d := by
  have hp : 0 < k := hj.trans_le hk
  have hu : 1 ≤ k/J := (one_le_div hj).mpr hk
  have hq := one_le_rpow hu hd.le
  have he : log (k/J) ≤ d⁻¹*(k/J)^d := by
    rw [← div_eq_inv_mul,le_div_iff₀ hd]
    have hh := add_one_le_exp (log (k/J)*d)
    rw [← rpow_def_of_pos (by positivity)] at hh
    linarith
  rw [log_div hp.ne' hj.ne'] at he
  have hx := log_le_log hj hb
  unfold noiseLevel
  have h₁ : log n ≤ log n*(k/J)^d := le_mul_of_one_le_right (by linarith) hq
  have h₂ : d⁻¹*(k/J)^d ≤ d⁻¹*log n*(k/J)^d :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn) (by positivity)
  linarith

theorem low_noise_le {n k : ℝ} (hk : 0 < k) (hu : k ≤ n) : noiseLevel n k ≤ 2*log n := by
  unfold noiseLevel
  linarith [log_le_log hk hu]

end NonparametricBayes.HeavyTailedSeries
