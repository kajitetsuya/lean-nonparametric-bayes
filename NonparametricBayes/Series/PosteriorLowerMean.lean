/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SlowPolynomial

/-! # Lower bounds on integrated posterior loss from small-ball errors
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. This is the posterior expectation of
the loss, averaged under the true experiment. Infinite losses
are allowed. The bound concerns posterior draws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_directData isMarkovKernel_directUpdate

theorem le_mean {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {R : Kernel X Θ} [IsMarkovKernel R]
    {L : Θ → ℝ≥0∞} (hl : Measurable L) {u : ℝ} (hu : 0 ≤ u)
    (h : (∫⁻ x, R x {θ | L θ ≤ ENNReal.ofReal u} ∂P) ≤ ENNReal.ofReal (1/2)) :
    ENNReal.ofReal (u/2) ≤ ∫⁻ x, ∫⁻ θ, L θ ∂R x ∂P := by
  let A := {θ | L θ ≤ ENNReal.ofReal u}
  have hm : MeasurableSet A := measurableSet_le hl measurable_const
  have he : (∫⁻ x, R x A ∂P) + (∫⁻ x, R x Aᶜ ∂P) = 1 := by
    rw [← lintegral_add_left (R.measurable_coe hm)]
    simp_rw [measure_add_measure_compl hm,measure_univ]
    simp
  have hh : ENNReal.ofReal (1/2) ≤ ∫⁻ x, R x Aᶜ ∂P := by
    have h₁ : ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    rw [h₁,← he]
    exact add_le_add h le_rfl
  rw [show u/2 = u*(1/2) by ring,ENNReal.ofReal_mul hu]
  refine (mul_le_mul' le_rfl hh).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral Aᶜ L)
  exact setLIntegral_mono' hm.compl fun θ hθ => le_of_not_ge (show ¬ L θ ≤ ENNReal.ofReal u from hθ)

variable {H : Measure ℝ} [IsProbabilityMeasure H] {α β : ℝ} {g : ℕ → ℝ}

theorem eventually_ofReal_lowerScale_le_lintegral_directData (ha : 0 < α) (hb : α < β)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (h : 0 < H (remote (bandFloor α))) :
    ∀ᶠ n in atTop, ENNReal.ofReal (lowerScale H α n/2) ≤
      ∫⁻ y, ∫⁻ f, sequenceLoss g f ∂directUpdate H (polySequence α) n y ∂directData n g := by
  filter_upwards [(tendsto_polynomial ha hb hg h).eventually
    (ge_mem_nhds (by positivity : (0:ℝ≥0∞) < ENNReal.ofReal (1/2)))] with n hn
  exact le_mean (show Measurable (sequenceLoss g) from Measurable.tsum fun _ => by fun_prop)
    (by unfold lowerScale lowerConstant;positivity) hn

theorem tendsto_polynomial_log (ha : 0 < α) (hb : α < β)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (h : 0 < H (remote (bandFloor α))) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => ∫⁻ y, directUpdate H (polySequence α) n y
      {f | sequenceDistance g f ≤ ENNReal.ofReal (baseRate α 0 n * (log n)^(-δ))}
      ∂directData n g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_polynomial ha hb hg h) (.of_forall fun _ => bot_le) ?_
  filter_upwards [log_lower_subset ha hd h g] with n hu
  exact lintegral_mono fun _ => measure_mono hu

end NonparametricBayes.HeavyTailedSeries
