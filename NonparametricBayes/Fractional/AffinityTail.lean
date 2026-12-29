/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PosteriorOdds
public import NonparametricBayes.Fractional.FractionalConstants

/-! # Contraction by a raw second moment on a prior witness
Bhattacharya, Pati, and Yang (2019), (3.1) and Theorem 3.1, pp. 46–47.
The affinity is the true expectation of each weight. We need no
uniform bound on the affinities outside the tested tail.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ}
    {w : X → Θ → ℝ≥0∞} {A W : Set Θ}

variable [IsProbabilityMeasure P]

theorem LogWeightBudget.mean_gt {f : X → ℝ≥0∞} {m : ℝ} (hm : 2 ≤ m)
    (h : LogWeightBudget P f 0 (ENNReal.ofReal m)) :
    ENNReal.ofReal (Real.exp (-m)) < ∫⁻ x, f x ∂P := by
  have hm' : 0 < m := by linarith
  by_contra! hb
  have hu := h.event_le hm' univ
  rw [measure_univ,mul_one,setLIntegral_univ,zero_add] at hu
  have hs := hu.trans (add_le_add le_rfl (mul_le_mul' le_rfl hb))
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_assoc,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,mul_one,← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hs
  field_simp at hs
  linarith

def smallAffinity (P : Measure X) (w : X → Θ → ℝ≥0∞) (z : ℝ) : Set Θ :=
  {θ | (∫⁻ x, w x θ ∂P) ≤ ENNReal.ofReal (Real.exp (-z))}

theorem affinity_tail_le [IsProbabilityMeasure π]
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    (hW : MeasurableSet W) {m x y : ℝ} (hm : 2 ≤ m) (hx : 0 < x) (hy : 0 ≤ y)
    (hp : ENNReal.ofReal (Real.exp (-m)) ≤ π W)
    (h : ∀ θ ∈ W, LogWeightBudget P (fun z => w z θ) 0 (ENNReal.ofReal m)) :
    P {z | ENNReal.ofReal (Real.exp (-y)) ≤
      updateKernel π w hw F z (smallAffinity P w (m+x+2*y))} ≤ ENNReal.ofReal (2*m/x^2) := by
  have ha : MeasurableSet (smallAffinity P w (m+x+2*y)) :=
    measurableSet_le hw.lintegral_prod_left measurable_const
  have hd : Disjoint W (smallAffinity P w (m+x+2*y)) := by
    refine disjoint_left.mpr fun θ hθ hθ' => ?_
    exact ((h θ hθ).mean_gt hm).not_ge (le_trans hθ'
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))))
  have h0 : π W ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hp).ne'
  refine weightedUpdate_tail_le_of_log_budget hw F hf ha hW h0 hd (by positivity)
    (by linarith) (Real.exp_pos _).le hy h ?_ (fractional_tail_constants_le hm hx y)
  rw [lintegral_lintegral_swap hw.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in smallAffinity P w (m+x+2*y), ENNReal.ofReal (Real.exp (-(m+x+2*y))) ∂π :=
      setLIntegral_mono' ha fun _ hθ => hθ
    _ ≤ ENNReal.ofReal (Real.exp (-(m+x+2*y))) := by
      rw [setLIntegral_const]
      exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
    _ = ENNReal.ofReal (Real.exp (-(x+2*y))) * ENNReal.ofReal (Real.exp (-m)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul' le_rfl hp

end NonparametricBayes
