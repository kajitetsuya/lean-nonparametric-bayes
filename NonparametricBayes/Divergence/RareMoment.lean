/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.RareLaw

/-! # Small squared distance with a large centered moment
For GV (2017), equation (8.8), p. 199. All bounds use a single
small event. The reverse density is uniformly bounded by two.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {s : Set X}

theorem rareLaw_kl_le (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    (kl P (rareLaw P s)).toReal ≤ P.real s * Real.log 2 := by
  have hp := isProbabilityMeasure_rareLaw hs ht
  rw [kl_toReal_eq_integral_llr _ _ (rareLaw_finiteKL hs ht)]
  have hi := finiteKL_integrable_llr (rareLaw_finiteKL hs ht)
  have he : P.real s * Real.log 2 = ∫ x, s.indicator (fun _ => Real.log 2) x ∂P := by
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
  rw [he]
  refine integral_mono_ae hi ((integrable_const _).indicator hs) ?_
  filter_upwards [llr_rareLaw_ae_eq_piecewise hs ht] with x hx
  rw [hx]
  by_cases h : x ∈ s
  · simp [h]
  have hl := Real.log_nonneg (splitFactor_mem_Icc_one ⟨measureReal_nonneg,ht⟩).1
  simp [h,hl]

theorem rareLaw_ratio_le (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    ∀ᵐ x ∂rareLaw P s, P.rnDeriv (rareLaw P s) x ≤ 2 := by
  have hp := isProbabilityMeasure_rareLaw hs ht
  have hq : rareLaw P s ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [hq.ae_le (llr_rareLaw_ae_eq_piecewise hs ht),exp_llr_of_ac' P (rareLaw P s) hq,
    Measure.rnDeriv_ne_top P (rareLaw P s)] with x hx he hf
  have hlog : llr P (rareLaw P s) x ≤ Real.log 2 := by
    rw [hx]
    by_cases h : x ∈ s
    · simp [h]
    rw [piecewise_eq_of_notMem _ _ _ h]
    exact (neg_nonpos.mpr
        (Real.log_nonneg (splitFactor_mem_Icc_one ⟨measureReal_nonneg,ht⟩).1)).trans
      (Real.log_nonneg (by norm_num))
  have hle := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by norm_num), show Real.exp _ = _ from he] at hle
  rw [← ENNReal.ofReal_toReal hf]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)

theorem ofReal_le_centeredLogMoment (hs : MeasurableSet s) (ht : P.real s ≤ 1/2)
    {k : ℝ} (hk : 0 < k) :
    letI := isProbabilityMeasure_rareLaw hs ht
    ENNReal.ofReal ((Real.log 2 / 2)^k * P.real s) ≤
      centeredLogMoment P (rareLaw P s) k (rareLaw_finiteKL hs ht) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (rareLaw_kl_le hs ht).trans
    (mul_le_mul_of_nonneg_right ht hl.le)
  unfold centeredLogMoment
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal (measure_ne_top _ _),
    ← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral s _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (llr_rareLaw_ae_eq_piecewise hs ht)] with x
      hx hy
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (half_pos hl).le _ hk.le
  rw [hy,piecewise_eq_of_mem _ _ _ hx]
  exact le_trans (by linarith) (le_abs_self _)

end NonparametricBayes
