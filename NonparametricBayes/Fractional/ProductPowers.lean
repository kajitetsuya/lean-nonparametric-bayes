/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.ExchangePowers
public import NonparametricBayes.Fractional.TemperedLimit

/-! # Identification of powered product posteriors
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (1) and (7), PDF pp. 4–5. Normalizing the powered
likelihood on the whole sequence gives exactly the product of
coordinate normalizations, provided the ordinary update factorizes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw isMarkovKernel_scalar
  isMarkovKernel_array isMarkovKernel_dataLaw isMarkovKernel_productUpdate

theorem weightedUpdate_eq_infinitePi_weightedUpdate {I E : Type*} [DecidableEq I]
    [MeasurableSpace E]
    (M : I → Measure E) [∀ i, IsProbabilityMeasure (M i)]
    {w : (I → E) → ℝ≥0∞} (hw : Measurable w) (hz : valid (Measure.infinitePi M) w)
    (v : I → E → ℝ≥0∞) (hv : ∀ i, Measurable (v i)) (ht : ∀ i, valid (M i) (v i))
    {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    (h : weightedUpdate (Measure.infinitePi M) w (Measure.infinitePi M) =
      Measure.infinitePi (fun i => weightedUpdate (M i) (v i) (M i))) :
    weightedUpdate (Measure.infinitePi M) (fun x => w x^ρ) (Measure.infinitePi M) =
      Measure.infinitePi (fun i => weightedUpdate (M i) (fun y => v i y^ρ) (M i)) := by
  refine eq_infinitePi_of_exchange _ _ fun i => measurePreserving_prod_weightedUpdate
      (exchange_involutive i)
    (measurePreserving_exchange M i) hw (hv i) hz (ht i) hr.le (powered_valid hr hu hw hz)
    (powered_valid hr hu (hv i) (ht i)) ?_
  rw [h]
  exact measurePreserving_exchange _ _

theorem likelihood_rpow_eq_weight {ρ : ℝ} (_hr : 0 < ρ) (t y f : ℝ) :
    likelihood t y f ^ ρ = weight ρ t y f := by
  rw [likelihood,weight,e,ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul,mul_comm]

theorem weightedUpdate_eq_array {I : Type*} [DecidableEq I] (M : I → Measure ℝ)
    [∀ i, IsProbabilityMeasure (M i)] (t y : I → ℝ)
    {w : (I → ℝ) → ℝ≥0∞} (hw : Measurable w) (hz : valid (Measure.infinitePi M) w)
    {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    (h : weightedUpdate (Measure.infinitePi M) w (Measure.infinitePi M) = productUpdate M t y) :
    weightedUpdate (Measure.infinitePi M) (fun f => w f^ρ) (Measure.infinitePi M) = array M ρ t y := by
  have hf (i : I) : Measurable (likelihood (t i) (y i)) :=
    (likelihood_measurable _).comp measurable_prodMk_left
  have he :=
      weightedUpdate_eq_infinitePi_weightedUpdate M hw hz (fun i => likelihood (t i) (y i)) hf
    (fun i => lintegral_likelihood_mem_Ioo_zero _ _ _) hr hu h
  simp_rw [likelihood_rpow_eq_weight hr] at he
  exact he

end NonparametricBayes.TemperedPosterior
