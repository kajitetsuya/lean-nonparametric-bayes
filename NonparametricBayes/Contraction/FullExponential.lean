/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.TangentEvidence
public import NonparametricBayes.Contraction.ExponentialEvidence

/-! # Exponential evidence without a prior reserve
For the exponential version of GV (2017), Lemma 8.21, p. 208.
Kaji's power-tail bounds enter through absolutelyContinuous_and_lintegral_le_of_power_tail. No
bounded likelihood ratio hypothesis is used.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem exponential_tangent_le {δ : ℝ} (hd : 0 < δ) (t y : ℝ) :
    1+δ ≤ Real.exp (δ*(y-t)) + δ*Real.exp t * Real.exp (-y) := by
  rw [mul_assoc,← Real.exp_add]
  linarith [Real.add_one_le_exp (δ*(y-t)),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t + -y)) hd.le]

variable {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ} [IsFiniteMeasure π]

/-- The failure probability is bounded by exp(z−δt) at a threshold
equal to the entire witness mass times exp(−t). -/
theorem evidence_full_exp_le {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K]
    {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W) (hp : π W ≠ 0)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {δ z : ℝ} (hd : 0 < δ) (hm : ∀ θ ∈ W, P ≪ K θ ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P (K θ) x)) ∂P) ≤ ENNReal.ofReal (Real.exp z))
    (t : ℝ) :
    P {x | (∫⁻ θ, w x θ ∂π) ≤ ENNReal.ofReal (Real.exp (-t)) * π W} ≤
      ENNReal.ofReal (Real.exp (z - δ*t)) := by
  have hc : ENNReal.ofReal (δ*Real.exp t) * ENNReal.ofReal (Real.exp (-t)) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  conv_rhs => rw [← div_one (ENNReal.ofReal _)]
  refine evidence_tangent_le hw hW hp one_ne_zero ENNReal.one_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hc ?_
  intro θ hθ E
  let g := fun x => ENNReal.ofReal (Real.exp (δ*(llr P (K θ) x - t)))
  have hg : Measurable g := by unfold g; fun_prop
  have hh : (∫⁻ x, g x ∂P) ≤ ENNReal.ofReal (Real.exp (z-δ*t)) := by
    unfold g
    simp only [mul_sub, Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (by fun_prop)]
    exact mul_le_mul' (hm θ hθ).2 le_rfl
  refine tangent_on_event_le hg ?_ ENNReal.ofReal_ne_top hh E
  filter_upwards [hV θ hθ, exp_neg_llr (hm θ hθ).1,
    (K θ).rnDeriv_lt_top P] with x hx hl ht
  have he : w x θ = ENNReal.ofReal (Real.exp (-llr P (K θ) x)) := by
    rw [hx, show Real.exp (-llr P (K θ) x) = _ from hl, ENNReal.ofReal_toReal ht.ne]
  have h := ENNReal.ofReal_le_ofReal (exponential_tangent_le hd t (llr P (K θ) x))
  rw [ENNReal.ofReal_add zero_le_one hd.le, ENNReal.ofReal_one,
    ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_mul' (Real.exp_pos _).le] at h
  rw [he]
  exact h

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (∀ i, X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]

theorem evidence_full_exp_product_le (q : Θ → ∀ i, Measure (X i))
    [∀ θ i, IsProbabilityMeasure (q θ i)] {W : Set Θ} (hW : MeasurableSet W)
    (hp : π W ≠ 0) (hK : ∀ θ ∈ W, K θ = Measure.pi (q θ))
    {δ : ℝ} (hd : 0 < δ) {z : I → ℝ} (hm : ∀ θ ∈ W, ∀ i, P i ≪ q θ i ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr (P i) (q θ i) x)) ∂P i) ≤
        ENNReal.ofReal (Real.exp (z i))) (t : ℝ) :
    Measure.pi P {x | (∫⁻ θ, ratio (Measure.pi P) K x θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-t)) * π W} ≤
      ENNReal.ofReal (Real.exp ((∑ i, z i) - δ*t)) := by
  refine evidence_full_exp_le (measurable_ratio _ _) hW hp (fun θ _ => ratio_ae _ _ θ) hd ?_ t
  intro θ hθ
  rw [hK θ hθ]
  have ha := fun i => (hm θ hθ i).1
  refine ⟨absolutelyContinuous_pi ha,?_⟩
  let f := fun i x => ENNReal.ofReal (Real.exp (δ * llr (P i) (q θ i) x))
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  calc
    _ = ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P := by
      apply lintegral_congr_ae
      filter_upwards [llr_pi_ae_eq_sum ha] with x hx
      rw [hx, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    _ ≤ _ := by
      rw [lintegral_pi_prod hf, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      exact Finset.prod_le_prod fun i _ => (hm θ hθ i).2

end NonparametricBayes
