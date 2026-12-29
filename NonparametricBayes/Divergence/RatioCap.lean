/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.BoundedLog
public import NonparametricBayes.Divergence.Separation
public import Mathlib.MeasureTheory.Function.EssSup

/-! # Essential likelihood caps and raw moment bounds
GV (2017), Lemma B.3, p. 519. A singular component forces infinite
cap. This prevents the RN derivative of the absolutely continuous
part from underestimating the required likelihood bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- Candidate-essential supremum of the forward likelihood ratio,
extended by infinity in the absence of absolute continuity. -/
def likelihoodCap (P Q : Measure X) := if P ≪ Q then essSup (P.rnDeriv Q) Q else ∞

theorem absolutelyContinuous_of_cap_ne_top (h : likelihoodCap P Q ≠ ∞) : P ≪ Q := by
  by_contra hn
  exact h (by simp [likelihoodCap,hn])

theorem ae_le_likelihoodCap (P Q : Measure X) :
    ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ likelihoodCap P Q := by
  by_cases h : P ≪ Q
  · rw [likelihoodCap, ite_eq_left h]
    exact ENNReal.ae_le_essSup _
  simp [likelihoodCap,h]

/-- Raw exponential remainder with the singular contribution preserved. -/
def logRemainder (P Q : Measure X) :=
  if P ≪ Q then ∫⁻ x, ENNReal.ofReal (Real.exp |llr P Q x| - 1 - |llr P Q x|) ∂P
  else ∞

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem one_le_likelihoodCap (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    1 ≤ likelihoodCap P Q := by
  by_cases ht : likelihoodCap P Q = ∞
  · simp [ht]
  have h := lintegral_mono_ae (ae_le_likelihoodCap P Q)
  rwa [Measure.lintegral_rnDeriv (absolutelyContinuous_of_cap_ne_top ht), lintegral_const,
    measure_univ, measure_univ, mul_one] at h

theorem cap_lt_top_of_hellinger_zero (h : hellingerSq P Q = 0) : likelihoodCap P Q < ∞ := by
  have he := eq_of_hellingerSq_zero h
  subst Q
  rw [likelihoodCap, ite_eq_left Measure.AbsolutelyContinuous.rfl]
  exact lt_of_le_of_lt (essSup_le_of_ae_le _ ((Measure.rnDeriv_self P).mono
    (fun _ hx => hx.le))) ENNReal.one_lt_top

theorem logMoment_le_cap (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 2 ≤ k) :
    logMoment P Q k ≤ k.factorial * (2 * likelihoodCap P Q) * hellingerSq P Q := by
  by_cases ht : likelihoodCap P Q = ∞
  · have hn : hellingerSq P Q ≠ 0 := fun h => (cap_lt_top_of_hellinger_zero h).ne ht
    rw [ht, ENNReal.mul_top (by norm_num : (2:ℝ≥0∞) ≠ 0),
      ENNReal.mul_top (by positivity : (k.factorial:ℝ≥0∞) ≠ 0), ENNReal.top_mul hn]
    exact le_top
  have hl : (1 : ℝ) ≤ (likelihoodCap P Q).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le_likelihoodCap P Q)
  have hm := (ae_le_likelihoodCap P Q).mono (fun _ h => ENNReal.toReal_mono ht h)
  refine (ratio_logMoment_le (absolutelyContinuous_of_cap_ne_top ht) hl hm hk).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_toReal ht, ENNReal.ofReal_natCast]
  norm_num

theorem exponential_remainder_le_cap (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    logRemainder P Q ≤
      2 * likelihoodCap P Q * hellingerSq P Q := by
  by_cases ht : likelihoodCap P Q = ∞
  · have hn : hellingerSq P Q ≠ 0 := fun h => (cap_lt_top_of_hellinger_zero h).ne ht
    rw [ht, ENNReal.mul_top (by norm_num : (2:ℝ≥0∞) ≠ 0), ENNReal.top_mul hn]
    exact le_top
  have hl : (1 : ℝ) ≤ (likelihoodCap P Q).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le_likelihoodCap P Q)
  have hm := (ae_le_likelihoodCap P Q).mono (fun _ h => ENNReal.toReal_mono ht h)
  rw [logRemainder, ite_eq_left (absolutelyContinuous_of_cap_ne_top ht)]
  refine (exponential_remainder_le (absolutelyContinuous_of_cap_ne_top ht) hl hm).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_toReal ht]
  norm_num

end NonparametricBayes
