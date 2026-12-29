/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.RelativePowerNormalizer
public import NonparametricBayes.Fractional.AffinityTail

/-! # Fractional posterior tail for a moving comparator
Bhattacharya, Pati, and Yang (2019), (2.4), pp. 44–45,
(3.1) and Theorem 3.1, pp. 46–47. Use m = n ε².
The estimator uses only model weights. The reference is needed
only for the loss and witness condition.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {r : X → ℝ≥0∞} {a : ℝ}

theorem fractional_divergence_tail [IsProbabilityMeasure P] [SigmaFinite μ]
    (hP : P ≪ μ) (hw : Measurable (Function.uncurry w))
    (hq : ∀ᵐ θ ∂π, (∫⁻ z, w z θ ∂μ) ≤ 1)
    (hr : Measurable r) (hz : ∀ᵐ z ∂P, r z ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Kernel X Θ) [IsMarkovKernel F]
    (ha : a ∈ Ioo (0:ℝ) 1) {W : Set Θ} (hW : MeasurableSet W)
    {m D t : ℝ} (hm : 2 ≤ m) (hD : 2 ≤ D) (ht : 0 < t)
    (hp : ENNReal.ofReal (Real.exp (-m)) ≤ π W)
    (h : ∀ θ ∈ W, ∃ g : X → ℝ, Measurable g ∧
      (∀ᵐ z ∂P, w z θ / r z = ENNReal.ofReal (Real.exp (-g z))) ∧
      (∫⁻ z, ENNReal.ofReal ((g z)^2) ∂P) ≤ ENNReal.ofReal m) :
    P {z | ENNReal.ofReal (Real.exp (-(t*m))) ≤
      updateKernel π (poweredWeights w a) (measurable_poweredWeights hw a) F z
        {θ | (↑(((D+3*t)*m)/(1-a)) : EReal) ≤ relativeDivergence P w r a θ}} ≤
      ENNReal.ofReal (2/((D-1+t)^2*m)) := by
  have hm' : 0 < m := by linarith
  have hd : 0 < D-1+t := by linarith
  have he := affinity_tail_le (relativePower_measurable hw hr a) F
    (ae_lintegral_relativePower_lt_top hP hw hq hz ha) hW hm (mul_pos hd hm') (mul_pos ht hm').le hp
    (fun θ hθ => logWeightBudget_powerWeight ha (f := fun z => w z θ / r z) (h θ hθ))
  rw [show m + (D-1+t)*m + 2*(t*m) = (D+3*t)*m by ring,
    show 2*m/((D-1+t)*m)^2 = 2/((D-1+t)^2*m) by field_simp] at he
  refine le_trans (measure_mono_ae ?_) he
  filter_upwards [updateKernel_ae_eq_updateKernel (π := π) hw hr hz F a] with z hz'
  intro h'
  rw [hz']
  have heq : smallAffinity P (relativePower w r a) ((D+3*t)*m) =
      {θ | (↑(((D+3*t)*m)/(1-a)) : EReal) ≤ relativeDivergence P w r a θ} := by
    ext θ
    exact (one_sub_le_affinityDivergence_iff ha.2 _).symm
  rw [heq]
  exact h'

end NonparametricBayes
