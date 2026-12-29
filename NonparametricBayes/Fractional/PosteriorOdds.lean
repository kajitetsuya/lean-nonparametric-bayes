/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes
public import NonparametricBayes.Fractional.WitnessEvent

/-! # A posterior tail bound by expected numerator and local log cost
Bhattacharya, Pati, and Yang (2019), Theorem 3.1, p. 47.
For a tail of mass at least exp(-y), the remaining evidence
is at most exp(y)-1 times the tail numerator.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞} {A W : Set Θ}

omit [IsFiniteMeasure π] in
theorem witness_le_odds {f : Θ → ℝ≥0∞} {G : Measure Θ} (hA : MeasurableSet A)
    (ha : Disjoint W A) (hf : (∫⁻ θ, f θ ∂π) < ∞) {y : ℝ} (hy : 0 ≤ y)
    (h : ENNReal.ofReal (Real.exp (-y)) ≤ weightedUpdate π f G A) :
    (∫⁻ θ in W, f θ ∂π) ≤ ENNReal.ofReal (Real.exp y - 1) * ∫⁻ θ in A, f θ ∂π := by
  have hn := lt_of_le_of_lt (setLIntegral_le_lintegral A f) hf
  apply ENNReal.le_of_add_le_add_right hn.ne
  rw [← lintegral_union hA ha,← add_one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (Real.one_le_exp hy)) zero_le_one,sub_add_cancel]
  refine (setLIntegral_le_lintegral _ f).trans ?_
  rw [← evidence_mul_update_eq (F := G) hA hf, mul_left_comm]
  refine (mul_one _).symm.le.trans (mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul' le_rfl h)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,ENNReal.ofReal_one]

theorem weightedUpdate_tail_le_of_log_budget [IsFiniteMeasure P]
    (hw : Measurable (Function.uncurry w)) (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hp : π W ≠ 0) (ha : Disjoint W A)
    {u D v B T y : ℝ} (hd : 0 < D) (hv : 0 ≤ v) (hb : 0 ≤ B) (hy : 0 ≤ y)
    (h : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) u (ENNReal.ofReal v))
    (he : (∫⁻ x, ∫⁻ θ in A, w x θ ∂π ∂P) ≤ ENNReal.ofReal B * π W)
    (ht : v/D^2 + 2/D * Real.exp (u+D) * ((Real.exp y-1)*B) ≤ (1+2/D)*T) :
    P {x | ENNReal.ofReal (Real.exp (-y)) ≤ updateKernel π w hw F x A} ≤ ENNReal.ofReal T := by
  let c := ENNReal.ofReal (Real.exp y - 1)
  let E := {x | (∫⁻ θ in W, w x θ ∂π) ≤ c * ∫⁻ θ in A, w x θ ∂π}
  have hc := sub_nonneg.mpr (Real.one_le_exp hy)
  have hm : MeasurableSet E :=
    measurableSet_le hw.lintegral_prod_right (measurable_const.mul hw.lintegral_prod_right)
  refine le_trans (measure_mono_ae ?_)
    (witness_event_le hw hW hp hd hv (mul_nonneg hc hb) h E ?_ ht)
  · filter_upwards [hf] with x hx using fun h' => witness_le_odds hA ha hx hy h'
  calc
    _ ≤ ∫⁻ x in E, c * ∫⁻ θ in A, w x θ ∂π ∂P := setLIntegral_mono' hm fun _ hx => hx
    _ ≤ ∫⁻ x, c * ∫⁻ θ in A, w x θ ∂π ∂P := setLIntegral_le_lintegral E _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc,mul_assoc]
      exact mul_le_mul' le_rfl he

end NonparametricBayes
