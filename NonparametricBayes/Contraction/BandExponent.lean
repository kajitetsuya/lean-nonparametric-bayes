/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandRisk
public import NonparametricBayes.Contraction.ResidualStrong

/-! # Fixed-multiple tail bounds on a sieve
GV (2017), Theorem 8.19(a)–(b), pp. 207–208. The probability of an
inadequate denominator is paid before scaling by the requested rate.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem layerSeries_le {t : ℝ} (ht : 1 ≤ t) : layerSeries t ≤ 2 * layerDecay t := by
  have hh : layerDecay t ≤ (2:ℝ≥0∞)⁻¹ := by
    have he : (2:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    rw [layerDecay,Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    exact ENNReal.inv_le_inv.mpr (by simpa using ENNReal.ofReal_le_ofReal he)
  have h : (2:ℝ≥0∞)⁻¹ ≤ 1 - layerDecay t := by
    apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
    exact (add_le_add le_rfl hh).trans_eq (by rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  rw [layerSeries,mul_comm 2]
  exact mul_le_mul' le_rfl (ENNReal.inv_le_iff_inv_le.mpr h)

theorem layerSeries_add_layerSeries_le {v t : ℝ} (hv : 1 ≤ v) (ht : 2*v ≤ t) :
    (layerSeries t + layerSeries t) / layerDecay v ≤ ENNReal.ofReal (4*Real.exp (-v)) := by
  have he := layerSeries_le (by linarith : 1 ≤ t)
  refine (ENNReal.div_le_div_right (add_le_add he he) _).trans ?_
  rw [show 2*layerDecay t + 2*layerDecay t = 4*layerDecay t by ring,layerDecay,layerDecay,
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (by norm_num))

theorem IsPosterior.band_exponential_le {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {W S : Set Θ} {d : Θ → ℝ} {r v c k : ℝ} {J m : ℕ}
    (hs : MeasurableSet S) (hd : Measurable d) (hW : MeasurableSet W) (hw : π W ≠ 0)
    (h : BandCosts P K π W S d r v c J) (hr : 0 < r) (hm : J ≤ m) (hm' : 0 < m)
    (hv : 1 ≤ v) (ht : 2*v ≤ layerScale c v m) (hk : 1 ≤ k)
    (hinfo : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ v ∧
      centeredLogMoment P (K θ) k hf ≤ ENNReal.ofReal ((Real.sqrt v)^k)) :
    P {x | layerDecay v ≤ R x {θ | θ ∈ S ∧ (m:ℝ)*r < d θ}} ≤
      ENNReal.ofReal ((Real.sqrt v)^(-k)) + ENNReal.ofReal (4*Real.exp (-v)) := by
  have hp : 0 < v := by linarith
  have he := hR.band_tail_le hs hd hw h hr hm hm' (by linarith) (by linarith)
    (measurable_ratio P K).lintegral_prod_right (withDensity_lintegral_ratio_le_bind P K π)
    (u := layerDecay v) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  refine he.trans (add_le_add ?_ (layerSeries_add_layerSeries_le hv ht))
  refine le_trans (measure_mono ?_)
      ((measure_lintegral_lt_le_of_moment (π := π) (measurable_ratio P K)
    hW (fun θ _ => ratio_ae _ _ θ) hp hk hinfo).trans_eq ?_)
  · intro x hx
    exact lt_of_lt_of_le hx (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by linarith))) le_rfl)
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hp k),
    ← Real.div_rpow (Real.sqrt_nonneg _) hp.le,Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  have h1 := Real.sqrt_pos.mpr hp
  rw [show Real.sqrt v / v = (Real.sqrt v)⁻¹ by field_simp; exact Real.sq_sqrt hp.le]

end NonparametricBayes
