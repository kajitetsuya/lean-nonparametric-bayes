/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.ExponentialMoment

/-!
# Exponential evidence under a power tail

GV (2017), Problems 8.6 and 8.8, p. 230. The prior witness can vary with the
sample. Power tails replace bounded ratios. Constants come from Kaji (2026),
Theorem 1. We use the reserve method rather than assuming uniform log bounds.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

section Single
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Chernoff bound for the reciprocal likelihood evaluated under the truth. -/
theorem likelihood_tail_exp_le (hac : P ≪ Q) {δ z : ℝ} (hδ : 0 < δ)
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P Q x)) ∂P) ≤ ENNReal.ofReal (Real.exp z))
    (t : ℝ) :
    P {x | Q.rnDeriv P x < ENNReal.ofReal (Real.exp (-t))} ≤
      ENNReal.ofReal (Real.exp (z - δ*t)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (δ * llr P Q x))) := by fun_prop
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  apply le_trans _ (ENNReal.div_le_div_right h _)
  apply le_trans _ (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top)
  apply measure_mono_ae
  filter_upwards [exp_neg_llr hac] with x hx
  intro he
  change Q.rnDeriv P x < ENNReal.ofReal (Real.exp (-t)) at he
  have hh : Real.exp (-llr P Q x) < Real.exp (-t) := by
    rw [show Real.exp (-llr P Q x) = _ from hx]
    exact ENNReal.toReal_lt_of_lt_ofReal he
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hh)).le hδ.le))

/-- Two deterministic budgets on the squared distance and the power tail
give an exponential transform estimate with no global boundedness. -/
theorem absolutelyContinuous_and_lintegral_le_of_power_tail {δ c : ℝ} (hc : 1 < c) (hδ : 0 < δ)
    (hd : δ ≤ 1)
    {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h₁ : hellingerSq P Q ≤ ENNReal.ofReal r)
    (h₂ : tailPower P Q c δ ≤ ENNReal.ofReal a) :
    P ≪ Q ∧ (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P Q x)) ∂P) ≤
      ENNReal.ofReal (Real.exp (δ * (klUpperCoeff c * r + δ⁻¹ * a) +
        (bernsteinUpperCoeff c δ * r + 2*a)/2)) := by
  have hK := (kl_le_hellinger_add_tailPower P Q hc hδ).trans
    (add_le_add (mul_le_mul' le_rfl h₁) (mul_le_mul' le_rfl h₂))
  have hB := (bernsteinSq_le_hellinger_add_tailPower hc hδ hd).trans
    (add_le_add (mul_le_mul' le_rfl h₁) (mul_le_mul' le_rfl h₂))
  have hk := klUpperCoeff_pos c
  have hb := bernsteinUpperCoeff_pos hc hδ
  rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (inv_pos.mpr hδ).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hK
  rw [← ENNReal.ofReal_mul hb.le, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hB
  have hf : FiniteKL P Q := hK.trans_lt ENNReal.ofReal_lt_top
  refine ⟨absolutelyContinuous_finiteKL hf,
      (likelihood_mgf_le hf (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)).trans ?_⟩
  have hk' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_ofReal (by positivity)] at hk' hb'
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  gcongr

end Single

variable {ι Θ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

/-- Product Chernoff inequality, allowing one-sided domination. -/
theorem likelihood_pi_tail_exp_le (h : ∀ i, P i ≪ Q i)
    {δ : ℝ} (hδ : 0 < δ) {z : ι → ℝ}
    (hm : ∀ i, (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr (P i) (Q i) x)) ∂P i) ≤
      ENNReal.ofReal (Real.exp (z i))) (t : ℝ) :
    Measure.pi P {x | (Measure.pi Q).rnDeriv (Measure.pi P) x < ENNReal.ofReal (Real.exp (-t))} ≤
      ENNReal.ofReal (Real.exp ((∑ i, z i) - δ*t)) := by
  apply likelihood_tail_exp_le (absolutelyContinuous_pi h) hδ _ t
  let f := fun i x => ENNReal.ofReal (Real.exp (δ * llr (P i) (Q i) x))
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  calc
    _ = ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P := by
      apply lintegral_congr_ae
      filter_upwards [llr_pi_ae_eq_sum h] with x hx
      rw [hx, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    _ ≤ _ := by
      rw [lintegral_pi_prod hf, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      exact Finset.prod_le_prod fun i _ => hm i

/-- Exponential failure bound for a prior witness, with no joint measurability
assumption on the coordinate derivatives. The chosen kernel supplies a jointly
measurable derivative on the whole experiment. -/
theorem evidence_exp_product_le [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (∀ i, X i)]
    {π : Measure Θ} [SFinite π] {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    {W : Set Θ} (hW : MeasurableSet W) (hK : ∀ θ ∈ W, K θ = Measure.pi (q θ))
    {d r : ℝ≥0∞} (hw : d + r ≤ π W) {δ : ℝ} (hδ : 0 < δ)
    {z : ι → ℝ} (hm : ∀ θ ∈ W, ∀ i, P i ≪ q θ i ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr (P i) (q θ i) x)) ∂P i) ≤
        ENNReal.ofReal (Real.exp (z i))) (t : ℝ) :
    r * Measure.pi P {x | (∫⁻ θ, ratio (Measure.pi P) K x θ ∂π) <
      ENNReal.ofReal (Real.exp (-t)) * d} ≤
      ENNReal.ofReal (Real.exp ((∑ i, z i) - δ*t)) * π W := by
  apply (evidence_failure_mul_le _ (measurable_ratio _ _) hw _).trans
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  refine le_trans ?_ (likelihood_pi_tail_exp_le (fun i => (hm θ hθ i).1)
    hδ (fun i => (hm θ hθ i).2) t)
  apply measure_mono_ae
  filter_upwards [ratio_ae (Measure.pi P) K θ] with x hx
  rw [hK θ hθ] at hx
  exact fun he => lt_of_eq_of_lt hx.symm he

end NonparametricBayes
