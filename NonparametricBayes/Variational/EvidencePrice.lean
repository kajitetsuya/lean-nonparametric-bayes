/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.MeanField
public import NonparametricBayes.Variational.VariationalSelection

/-! # Controlling posterior entropy by an unnormalized objective
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 5, 8,
and 23–24. Work with a likelihood relative to the truth.
The log of its integral enters the identity. Bounding it
pointwise by the integral avoids any log-integrability
assumption on the predictive likelihood.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log log_exp exp_pos log_le_sub_one_of_pos)
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {prior Q V : Measure Θ} [IsProbabilityMeasure prior]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure V]

theorem klDiv_weightedUpdate_le {w : Θ → ℝ≥0∞}
    (hz : (∫⁻ θ, w θ ∂prior) ∈ Ioo (0:ℝ≥0∞) ∞)
    {c : ℝ} (hc : 0 ≤ c)
    (h : (↑(-c) : EReal) ≤ variationalValue Q (prior.withDensity w)) :
    klDiv Q (weightedUpdate prior w prior) ≤ (∫⁻ θ, w θ ∂prior) + ENNReal.ofReal c := by
  rw [variationalValue_update Q prior prior hz] at h
  split at h
  · exact (not_le.mpr (EReal.bot_lt_coe _) h).elim
  rename_i hf
  have he := EReal.coe_le_coe_iff.mp h
  have hp := ENNReal.toReal_pos hz.1.ne' hz.2.ne
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.add_ne_top.mpr
    ⟨hz.2.ne,ENNReal.ofReal_ne_top⟩),ENNReal.toReal_add hz.2.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc]
  linarith [log_le_sub_one_of_pos hp]

theorem variationalValue_logWeight_eq (prior Q : Measure Θ) [IsProbabilityMeasure prior]
    [IsProbabilityMeasure Q] (hq : klDiv Q prior ≠ ∞)
    {l : Θ → ℝ} (hl : Measurable l) (hi : Integrable l Q)
    (hz : (∫⁻ θ, ENNReal.ofReal (exp (l θ)) ∂prior) < ∞) :
    variationalValue Q (prior.withDensity (fun θ => ENNReal.ofReal (exp (l θ)))) =
      ↑((∫ θ, l θ ∂Q) - (klDiv Q prior).toReal) := by
  have : IsFiniteMeasure (prior.withDensity (fun θ => ENNReal.ofReal (exp (l θ)))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ];exact hz⟩
  have hh := variationalValue_density_eq (Q := Q) (π := prior) (w := fun θ => exp (l θ))
    (show FiniteKL Q prior from lt_top_iff_ne_top.mpr hq) hl.exp
    (ae_of_all _ fun _ => exp_pos _) (by simpa using hi)
  simpa only [log_exp,kl] using hh

theorem lintegral_klDiv_weightedUpdate_le {P : Measure X} [IsProbabilityMeasure P]
    {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (he : ∀ᵐ θ ∂prior, (∫⁻ x, w x θ ∂P) ≤ 1)
    (hz : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂prior) ∈ Ioo (0:ℝ≥0∞) ∞)
    (q : X → Measure Θ) [∀ x, IsProbabilityMeasure (q x)]
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂P, (↑(-c) : EReal) ≤ variationalValue (q x) (prior.withDensity (w x))) :
    (∫⁻ x, klDiv (q x) (weightedUpdate prior (w x) prior) ∂P) ≤ 1 + ENNReal.ofReal c := by
  have hh : (∫⁻ x, klDiv (q x) (weightedUpdate prior (w x) prior) ∂P) ≤
      ∫⁻ x, (∫⁻ θ, w x θ ∂prior) + ENNReal.ofReal c ∂P := by
    apply lintegral_mono_ae
    filter_upwards [h,hz] with x hx hz'
    exact klDiv_weightedUpdate_le hz' hc hx
  refine hh.trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_lintegral_swap hw.aemeasurable]
  exact add_le_add ((lintegral_mono_ae he).trans (by simp)) le_rfl

end NonparametricBayes
