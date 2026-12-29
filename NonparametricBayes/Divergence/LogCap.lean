/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogCutoff
public import NonparametricBayes.Divergence.RatioCap

/-! # Essential likelihood bounds with logarithmic cost
GV (2017), Lemma B.2, p. 518, last two displays.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

theorem log_weight_le {M : ℝ} (h : 1 ≤ M) :
    1 + log M ≤ M ∧ (1 + log M)^2 ≤ 2*M := by
  have hp : 0 < M := by linarith
  have hs := Real.sum_le_exp_of_nonneg (Real.log_nonneg h) 3
  rw [Real.exp_log hp] at hs
  norm_num [Finset.sum_range_succ,Nat.factorial] at hs
  exact ⟨by linarith [Real.log_le_sub_one_of_pos hp], by linarith⟩

theorem tailLogMoment_eq_zero_of_log_cap (h : P ≪ Q) {L : ℝ}
    (hu : ∀ᵐ x ∂Q, llr P Q x ≤ L) (k : ℝ) :
    tailLogMoment P Q (exp L) k = 0 := by
  rw [tailLogMoment_of_ac h]
  have he : P (tailEvent P Q (exp L)) = 0 := by
    apply h
    simpa [tailEvent] using ae_iff.mp hu
  rw [Measure.restrict_eq_zero.mpr he, lintegral_zero_measure]

/-- Extended log penalty for the essential likelihood supremum. -/
noncomputable def logCap (P Q : Measure X) : ℝ≥0∞ :=
  if likelihoodCap P Q = ∞ then ∞ else ENNReal.ofReal (1+log (likelihoodCap P Q).toReal)

theorem logCap_le_likelihoodCap_and_sq_logCap_le (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    logCap P Q ≤ likelihoodCap P Q ∧ (logCap P Q)^2 ≤ 2 * likelihoodCap P Q := by
  by_cases ht : likelihoodCap P Q = ∞
  · simp [logCap,ht]
  have hl : (1 : ℝ) ≤ (likelihoodCap P Q).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le_likelihoodCap P Q)
  obtain ⟨h1,h2⟩ := log_weight_le hl
  rw [logCap, ite_eq_right ht, ← ENNReal.ofReal_pow (by linarith [Real.log_nonneg hl])]
  have hh := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_toReal ht] at hh
  exact ⟨(ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal ht), by simpa using hh⟩

theorem kl_le_logCap_and_logMoment_le (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    kl P Q ≤ 3 * logCap P Q * hellingerSq P Q ∧
    logMoment P Q 2 ≤ 9 * (logCap P Q)^2 * hellingerSq P Q := by
  by_cases ht : likelihoodCap P Q = ∞
  · have hn : hellingerSq P Q ≠ 0 := fun h => (cap_lt_top_of_hellinger_zero h).ne ht
    simp [logCap,ht,ENNReal.top_mul hn]
  have hl : (1 : ℝ) ≤ (likelihoodCap P Q).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le_likelihoodCap P Q)
  let L := 1 + log (likelihoodCap P Q).toReal
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hl)
  have hp : 0 ≤ L := by linarith
  have hu : ∀ᵐ x ∂Q, llr P Q x ≤ L := by
    filter_upwards [ae_le_likelihoodCap P Q] with x hx
    unfold llr
    rcases (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)).eq_or_lt with he|he
    · rw [← he,Real.log_zero]
      exact hp
    exact (Real.log_le_log he (ENNReal.toReal_mono ht hx)).trans (le_add_of_nonneg_left zero_le_one)
  have hz := tailLogMoment_eq_zero_of_log_cap (absolutelyContinuous_of_cap_ne_top ht) hu
  have hk := kl_le_two P Q hL
  have hv := second_log_cutoff_le P Q hp
  rw [hz,add_zero] at hk hv
  have h1 : 2+L ≤ 3*L := by linarith
  have h2 : (2+L)^2 ≤ 9*L^2 := by nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
  have hk' := hk.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _)
  have hv' := hv.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)] at hk'
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_pow hp] at hv'
  simpa [logCap,ht,L] using And.intro hk' hv'

end NonparametricBayes
