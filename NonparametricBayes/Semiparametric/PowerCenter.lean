/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.ShiftedAffinity
public import NonparametricBayes.Fractional.FractionalContraction

/-! # Effective sample size in the prior mass condition
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 4.1, PDF p. 26. A free log-ratio center includes the KL mean. The variance is multiplied by the square of the power.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Real (exp)
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {r : X → ℝ≥0∞} {a m : ℝ}

theorem logWeightBudget_powerWeight {f : X → ℝ≥0∞} (ha : a ∈ Ioo (0:ℝ) 1) (hm : 0 ≤ m)
    (h : LogWeightBudget P f m (ENNReal.ofReal m)) :
    LogWeightBudget P (fun x => powerWeight (f x) a) (a*m) (ENNReal.ofReal (a*m)) := by
  obtain ⟨g,b,hg,hb,he,hv⟩ := h
  refine ⟨fun x => a*g x,a*b,measurable_const.mul hg,
    mul_le_mul_of_nonneg_left hb ha.1.le,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [powerWeight,hx,ENNReal.toReal_ofReal (Real.exp_pos _).le,← Real.exp_mul,
      neg_mul,mul_comm (g x)]
  simp_rw [← mul_sub,mul_pow,ENNReal.ofReal_mul (sq_nonneg a)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hv).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg a)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by nlinarith [ha.1,ha.2]) hm)

def distant (P : Measure X) (w : X → Θ → ℝ≥0∞) (r : X → ℝ≥0∞) (a m : ℝ) :=
  {θ | (↑(4*(a*m)/(1-a)) : EReal) ≤ relativeDivergence P w r a θ}

theorem measurableSet_distant (P : Measure X) (hw : Measurable (Function.uncurry w))
    (hr : Measurable r) (ha : a < 1) (m : ℝ) [IsProbabilityMeasure P] :
    MeasurableSet (distant P w r a m) := by
  have he : distant P w r a m = smallAffinity P (relativePower w r a) (4*(a*m)) := by
    ext θ
    exact one_sub_le_affinityDivergence_iff ha _
  rw [he]
  exact measurableSet_le (relativePower_measurable hw hr a).lintegral_prod_left measurable_const

theorem effective_tail_le [IsProbabilityMeasure P] [SigmaFinite μ]
    (hP : P ≪ μ) (hw : Measurable (Function.uncurry w))
    (hq : ∀ᵐ θ ∂π, (∫⁻ z, w z θ ∂μ) ≤ 1)
    (hr : Measurable r) (hz : ∀ᵐ z ∂P, r z ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Kernel X Θ) [IsMarkovKernel F]
    (ha : a ∈ Ioo (0:ℝ) 1) {W : Set Θ} (hW : MeasurableSet W)
    (hm : 2 ≤ a*m) (hp : ENNReal.ofReal (exp (-(a*m))) ≤ π W)
    (h : ∀ θ ∈ W, LogWeightBudget P (fun z => w z θ / r z) m (ENNReal.ofReal m)) :
    P {z | ENNReal.ofReal (exp (-(a*m/2))) ≤
      updateKernel π (poweredWeights w a) (measurable_poweredWeights hw a) F z
        (distant P w r a m)} ≤ ENNReal.ofReal (2/(a*m)) := by
  have hu : 0 < a*m := by linarith
  have hm' : 0 ≤ m := nonneg_of_mul_nonneg_right hu.le ha.1
  have he := centered_affinity_tail_le (relativePower_measurable hw hr a) F
    (ae_lintegral_relativePower_lt_top hP hw hq hz ha) hW hm hu (show 0 ≤ a*m/2 by linarith) hp
    (fun θ hθ => logWeightBudget_powerWeight ha hm' (h θ hθ))
  rw [show a*m+(a*m+a*m+2*(a*m/2)) = 4*(a*m) by ring,
    show 2*(a*m)/(a*m)^2 = 2/(a*m) by field_simp] at he
  refine le_trans (measure_mono_ae ?_) he
  filter_upwards [updateKernel_ae_eq_updateKernel (π := π) hw hr hz F a] with z hz'
  intro h'
  rw [hz']
  have heq : smallAffinity P (relativePower w r a) (4*(a*m)) = distant P w r a m := by
    ext θ
    exact (one_sub_le_affinityDivergence_iff ha.2 _).symm
  rw [heq]
  exact h'

end NonparametricBayes.FractionalPosterior
