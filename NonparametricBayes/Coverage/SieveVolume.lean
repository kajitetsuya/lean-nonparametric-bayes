/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BandEvidence
public import NonparametricBayes.Posterior.Update

/-! # A conditional posterior small-ball inequality
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A4, PDF p. 9 and Section 5, pp. 28–30. A witness inside the sieve may represent only a fraction of the prior reference ball. The bound tracks this fraction explicitly.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {ρ F : Measure X}
    {w : X → ℝ≥0∞} {A W : Set X} {u b v : ℝ}

theorem measure_weightedUpdate_le (hA : MeasurableSet A)
    (hn : (∫⁻ x, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hd : ENNReal.ofReal (exp (-u))*ρ W ≤ ∫⁻ x, w x ∂ρ)
    (hw : ∀ x ∈ A, w x ≤ ENNReal.ofReal (exp b))
    (hp : ρ A ≤ ENNReal.ofReal (exp v)*ρ W) :
    weightedUpdate ρ w F A ≤ ENNReal.ofReal (exp (b+v+u)) := by
  rw [weightedUpdate_apply hn hA,ENNReal.div_le_iff hn.1.ne' hn.2.ne]
  refine (setLIntegral_mono' hA hw).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl hp).trans (le_trans ?_ (mul_le_mul' le_rfl hd))
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,add_neg_cancel_right]

theorem factor_le {C K η : ℝ} (hη : 0 < η) (hK : 1 ≤ K)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ exp (-(C+1)/η)) :
    exp (C*K+η*K*log δ) ≤ exp (-K) := by
  have ht := (log_le_iff_le_exp hδ).mpr hd
  have hh := (le_div_iff₀ hη).mp ht
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hh (zero_le_one.trans hK)]

theorem lost_reference_le {S : Set X} [IsFiniteMeasure ρ] (hs : MeasurableSet S)
    (h : ρ (W ∩ S) ≤ ρ W/2) : ρ W ≤ 2*ρ Sᶜ := by
  have he := measure_inter_add_sdiff W hs (μ := ρ)
  have hh := measure_mono (μ := ρ) (show W \ S ⊆ Sᶜ from fun _ hx => hx.2)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ht
  have hu := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_div,ENNReal.toReal_ofNat] at hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  linarith [ENNReal.toReal_mono (measure_ne_top _ _) hh]

end NonparametricBayes.SieveCoverage
