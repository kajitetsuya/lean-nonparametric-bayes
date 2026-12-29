/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.AffinityTail
public import NonparametricBayes.Fractional.DensityPowerUpdate

/-! # An allowance for the center of the log-weight
Bhattacharya, Pati, and Yang (2019), p. 47, remark before
Theorem 3.1. A center at most u costs an additive u on the
negative log affinity scale. In the variance variant use u = α n ε².
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {A W : Set Θ}

theorem LogWeightBudget.shift {f : X → ℝ≥0∞} {u : ℝ} {v : ℝ≥0∞}
    (h : LogWeightBudget P f u v) :
    LogWeightBudget P (fun z => ENNReal.ofReal (Real.exp u) * f z) 0 v := by
  obtain ⟨g,b,hg,hb,he,hv⟩ := h
  refine ⟨fun z => g z-u,b-u,hg.sub measurable_const,sub_nonpos.mpr hb,?_,?_⟩
  · filter_upwards [he] with z hz
    rw [hz,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_sub,sub_eq_add_neg]
  simp only [sub_sub_sub_cancel_right]
  exact hv

theorem centered_affinity_tail_le [IsProbabilityMeasure P]
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ z ∂P, (∫⁻ θ, w z θ ∂π) < ∞)
    (hW : MeasurableSet W) {m x y u : ℝ} (hm : 2 ≤ m) (hx : 0 < x) (hy : 0 ≤ y)
    (hp : ENNReal.ofReal (Real.exp (-m)) ≤ π W)
    (h : ∀ θ ∈ W, LogWeightBudget P (fun z => w z θ) u (ENNReal.ofReal m)) :
    P {z | ENNReal.ofReal (Real.exp (-y)) ≤
      updateKernel π w hw F z (smallAffinity P w (u+(m+x+2*y)))} ≤ ENNReal.ofReal (2*m/x^2) := by
  let c := ENNReal.ofReal (Real.exp u)
  let w' := fun z θ => c*w z θ
  have hw' : Measurable (Function.uncurry w') := measurable_const.mul hw
  have hc : c ∈ Ioo (0:ℝ≥0∞) ∞ := ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),ENNReal.ofReal_lt_top⟩
  have hf' : ∀ᵐ z ∂P, (∫⁻ θ, w' z θ ∂π) < ∞ := by
    filter_upwards [hf] with z hz
    unfold w'
    rw [lintegral_const_mul' _ _ hc.2.ne]
    exact ENNReal.mul_lt_top hc.2 hz
  refine le_trans (measure_mono ?_)
    (affinity_tail_le hw' F hf' hW hm hx hy hp (fun θ hθ => (h θ hθ).shift))
  intro z hz
  change _ ≤ weightedUpdate π (fun θ => c*w z θ) (F z) _
  rw [weightedUpdate_scale _ _ _ hc]
  refine le_trans hz (measure_mono ?_)
  intro θ hθ
  change (∫⁻ z, c * w z θ ∂P) ≤ _
  rw [lintegral_const_mul' _ _ hc.2.ne]
  apply (mul_le_mul' (le_refl c) hθ).trans
  unfold c
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show u + -(u+(m+x+2*y)) = -(m+x+2*y) by ring]

end NonparametricBayes
