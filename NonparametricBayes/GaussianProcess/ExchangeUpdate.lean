/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.ExchangePowers
public import NonparametricBayes.GaussianProcess.NormalLog

/-! # Coordinate posteriors from scalar log-density increments
Rosa, arXiv:2512.20503v1, Theorem 1, p. 6. Updating an infinite product needs no
infinite product of likelihoods. Only increments under coordinate
replacement need to match the target marginal density ratios.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open TemperedPosterior

variable {I E : Type*} [DecidableEq I] [MeasurableSpace E]

theorem weightedUpdate_eq_infinitePi (P Q : I → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {r : I → E → ℝ≥0∞} (hr : ∀ i, Measurable (r i))
    (hq : ∀ i, Q i = (P i).withDensity (r i))
    {w : (I → E) → ℝ≥0∞} (hw : Measurable w) (hz : valid (Measure.infinitePi P) w)
    (he : ∀ i f x, w (Function.update f i x) * r i (f i) = w f * r i x) :
    weightedUpdate (Measure.infinitePi P) w (Measure.infinitePi P) = Measure.infinitePi Q := by
  refine eq_infinitePi_of_exchange Q _ fun i => ?_
  have hm : Measurable (normalize (Measure.infinitePi P) w) := measurable_const.smul hw
  rw [weightedUpdate_eq_withDensity_normalize hw hz,hq i,prod_withDensity hm (hr i)]
  refine (measurePreserving_withDensity_iff_comp_ae_eq (exchange_involutive i)
      (measurePreserving_exchange P i)
    ((hm.comp measurable_fst).mul ((hr i).comp measurable_snd))).mpr ?_
  refine ae_of_all _ fun z => ?_
  simp only [Function.comp_apply,exchange,Pi.mul_apply,TemperedPosterior.normalize,Pi.smul_apply,smul_eq_mul,mul_assoc,he]

def logChange (m : ℝ) (w v : ℝ≥0) (x : ℝ) :=
  log (gaussianPDFReal m w x) - log (gaussianPDFReal 0 v x)

theorem normalized_change_eq (m : ℝ) {w v : ℝ≥0} (hw : w ≠ 0) (hv : v ≠ 0) :
    gaussianReal m w = (gaussianReal 0 v).withDensity
      (fun x => ENNReal.ofReal (exp (logChange m w v x))) := by
  rw [gaussianReal_of_var_ne_zero _ hw,gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold logChange;fun_prop)]
  congr 1
  funext x
  have h₁ := gaussianPDFReal_pos 0 v x hv
  have h₂ := gaussianPDFReal_pos m w x hw
  simp only [logChange,exp_sub,exp_log h₁,exp_log h₂,gaussianPDF,Pi.mul_apply]
  rw [← ENNReal.ofReal_mul h₁.le,mul_div_cancel₀ _ h₁.ne']

theorem likelihood_valid {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hh : ∀ x, f x ≤ 0) :
    valid μ (fun x => ENNReal.ofReal (exp (f x))) := by
  constructor
  · by_contra! h
    have he := (lintegral_eq_zero_iff hf.exp.ennreal_ofReal).mp (nonpos_iff_eq_zero.mp h)
    obtain ⟨x,hx⟩ := he.exists
    exact (ENNReal.ofReal_pos.mpr (exp_pos (f x))).ne' hx
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1)
    (fun x => ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (hh x)))) ?_
  simp

end NonparametricBayes.RidgeRegression
