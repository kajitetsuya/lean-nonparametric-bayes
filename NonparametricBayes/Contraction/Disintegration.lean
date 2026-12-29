/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Experiment

/-!
# Posterior risk without domination of the experiment

GV (2017), §1.3 and (8.7), pp. 6–7 and 197–198. Only the predictive law
needs a lower bound, which may be local and need not be an exact density.
No claim that individual sampling laws have common support is used.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
  {R : Kernel X Θ} [IsMarkovKernel R] {A : Set Θ}

/-- Reweighting the predictive law by a posterior event is equivalent to restricting
the prior before sampling. This holds for any chosen reverse disintegration. -/
theorem IsPosterior.restrict_prior_eq (h : IsPosterior π K R) (hA : MeasurableSet A) :
    (K ∘ₘ π).withDensity (fun x => R x A) = K ∘ₘ π.restrict A := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.bind_apply hs K.aemeasurable,
    ← Measure.compProd_apply_prod hs hA, ← Measure.compProd_apply_prod hA hs]
  unfold IsPosterior at h
  rw [h, Measure.map_apply measurable_swap (hs.prod hA), preimage_swap_prod]

/-- Transfer a posterior-weighted loss to the experiment itself. -/
theorem IsPosterior.integrate_eq (h : IsPosterior π K R) (hA : MeasurableSet A)
    {b : X → ℝ≥0∞} (hb : Measurable b) :
    (∫⁻ x, R x A * b x ∂(K ∘ₘ π)) = ∫⁻ θ in A, ∫⁻ x, b x ∂K θ ∂π := by
  calc
    _ = ∫⁻ x, b x ∂(K ∘ₘ π).withDensity (fun x => R x A) :=
      (lintegral_withDensity_eq_lintegral_mul _ (R.measurable_coe hA) hb).symm
    _ = _ := by
      rw [h.restrict_prior_eq hA, Measure.lintegral_bind K.aemeasurable hb.aemeasurable]

/-- Any measurable predictive lower density gives a testing inequality, for
arbitrary observation spaces, including non-dominated statistical models. -/
theorem IsPosterior.risk_le (h : IsPosterior π K R) (hA : MeasurableSet A)
    {P : Measure X} {Z a b : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    (ha : Measurable a) (hb : Measurable b) (hs : ∀ x, 1 ≤ a x + b x)
    {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞) :
    (∫⁻ x, R x A ∂P) ≤ (∫⁻ x, a x ∂P) + P {x | Z x < z} +
      z⁻¹ * ∫⁻ θ in A, ∫⁻ x, b x ∂K θ ∂π := by
  let E := {x | Z x < z}
  have hE : MeasurableSet E := measurableSet_lt hZ measurable_const
  have hg : Measurable (fun x => a x + E.indicator 1 x) :=
    ha.add (measurable_const.indicator hE)
  have hm : Measurable (fun x => R x A * b x) := (R.measurable_coe hA).mul hb
  have hn : Measurable (fun x => Z x * (R x A * b x)) := hZ.mul hm
  calc
    _ ≤ ∫⁻ x, (a x + E.indicator 1 x) + z⁻¹ * (Z x * (R x A * b x)) ∂P := by
      refine lintegral_mono fun x => ?_
      have hq : R x A ≤ 1 := prob_le_one
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact hq.trans (le_add_self.trans le_self_add)
      have hzx : z ≤ Z x := le_of_not_gt hx
      rw [indicator_of_notMem hx, add_zero]
      apply (split_risk_le hq (hs x) le_rfl).trans
      apply add_le_add le_rfl
      calc
        _ = z⁻¹ * (z * (R x A * b x)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul, mul_comm]
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hzx le_rfl)
    _ ≤ _ := by
      rw [lintegral_add_left hg, lintegral_add_left ha, lintegral_indicator_one hE,
        lintegral_const_mul _ hn, ← h.integrate_eq hA hb]
      apply add_le_add le_rfl
      apply mul_le_mul' le_rfl
      exact (lintegral_withDensity_eq_lintegral_mul P hZ hm).symm.le.trans
        (lintegral_mono' hl le_rfl)

/-- The integrated absolutely continuous parts form a predictive lower density,
even when their mixture misses a diffuse component of the predictive law. -/
theorem withDensity_lintegral_ratio_le_bind [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (P : Measure X) [IsProbabilityMeasure P] (K : Kernel Θ X) [IsMarkovKernel K]
    (π : Measure Θ) [IsFiniteMeasure π] :
    P.withDensity (fun x => ∫⁻ θ, ratio P K x θ ∂π) ≤ K ∘ₘ π := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [withDensity_apply _ hs, Measure.bind_apply hs K.aemeasurable,
    lintegral_lintegral_swap (measurable_ratio P K).aemeasurable]
  refine lintegral_mono fun θ => ?_
  rw [lintegral_congr_ae (ae_restrict_of_ae (ratio_ae P K θ))]
  exact Measure.setLIntegral_rnDeriv_le s

end NonparametricBayes
