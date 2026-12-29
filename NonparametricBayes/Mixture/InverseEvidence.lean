/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Contraction
public import NonparametricBayes.Contraction.Product

/-! # Lower bounds for the evidence from inverse likelihood ratios
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 1, PDF p. 6. If the mean of the inverse likelihood ratio is bounded on a set of parameters, then the evidence is at least a multiple of the prior mass of this set, with probability close to one. No logarithms are needed. The bound holds without a common dominating measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.InverseEvidence

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace.CountableOrCountablyGenerated Θ X]
  {P : Measure X} [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K] {π : Measure Θ} [IsFiniteMeasure π]

/-- A small likelihood ratio is unlikely if the mean of the inverse ratio is bounded. -/
theorem ratio_tail_le {θ : Θ} (h : P ≪ K θ) (c : ℝ≥0∞) (hc : c ≠ ∞) : P {x | ratio P K x θ < c} ≤
    c*∫⁻ x, P.rnDeriv (K θ) x ∂P := by
  rcases eq_or_ne c 0 with rfl | h₀
  · simp
  have h₁ : P {x | ratio P K x θ < c} ≤ P {x | c⁻¹ ≤ P.rnDeriv (K θ) x} := by
    refine measure_mono_ae ?_
    filter_upwards [ratio_ae P K θ,Measure.inv_rnDeriv h] with x hx hx' hlt
    change ratio P K x θ < c at hlt
    rw [hx,← hx',Pi.inv_apply] at hlt
    exact (ENNReal.inv_lt_iff_inv_lt.mp hlt).le
  calc _ ≤ c*(c⁻¹*P {x | c⁻¹ ≤ P.rnDeriv (K θ) x}) := by rwa [← mul_assoc,ENNReal.mul_inv_cancel h₀ hc,one_mul]
    _ ≤ _ := mul_le_mul_right (mul_meas_ge_le_lintegral (Measure.measurable_rnDeriv _ _) _) _

/-- **A lower bound for the evidence.** -/
theorem evidence_tail_le {W : Set Θ} (hW : MeasurableSet W) {B c d r : ℝ≥0∞} (hc : c ≠ ∞)
    (hm : d+r ≤ π W) (h : ∀ θ ∈ W, P ≪ K θ ∧ ∫⁻ x, P.rnDeriv (K θ) x ∂P ≤ B) :
    r*P {x | ∫⁻ θ, ratio P K x θ ∂π < c*d} ≤ c*B*π W := by
  refine (evidence_failure_mul_le P (measurable_ratio P K) hm c).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  exact (ratio_tail_le (h θ hθ).1 c hc).trans (mul_le_mul_right (h θ hθ).2 c)

/-- The evidence is at least a fixed multiple of the prior mass of the set, except on an event of small probability. -/
theorem evidence_half_le {W : Set Θ} (hW : MeasurableSet W) (h₀ : π W ≠ 0) {B c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ θ ∈ W, P ≪ K θ ∧ ∫⁻ x, P.rnDeriv (K θ) x ∂P ≤ B) :
    P {x | ∫⁻ θ, ratio P K x θ ∂π < c*(π W/2)} ≤ 2*(c*B) := by
  have ht : π W ≠ ∞ := measure_ne_top π W
  have h₁ := evidence_tail_le (d := π W/2) (r := π W/2) hW hc (ENNReal.add_halves _).le h
  have h₂ : π W/2 ≠ 0 := (ENNReal.half_pos h₀).ne'
  have h₃ : π W/2 ≠ ∞ := ENNReal.div_ne_top ht two_ne_zero
  refine (ENNReal.mul_le_mul_iff_right h₂ h₃).mp (h₁.trans (le_of_eq ?_))
  rw [mul_left_comm (π W/2),mul_comm (π W/2) (c*B),mul_left_comm,ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **Posterior risk.** The posterior probability of a set is small if the prior mean of the errors of a test on this set is small relative to the prior mass of a set with bounded inverse ratios. -/
theorem posterior_risk_le {R : Kernel X Θ} [IsMarkovKernel R] (hR : IsPosterior π K R) {A W : Set Θ}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (h₀ : π W ≠ 0)
    {B c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (h : ∀ θ ∈ W, P ≪ K θ ∧ ∫⁻ x, P.rnDeriv (K θ) x ∂P ≤ B) {S : Set X} (hS : MeasurableSet S) :
    ∫⁻ x, R x A ∂P ≤ P S+2*(c*B)+(c*(π W/2))⁻¹*∫⁻ θ in A, K θ Sᶜ ∂π := by
  have hz : c*(π W/2) ≠ 0 := mul_ne_zero hc₀ (ENNReal.half_pos h₀).ne'
  have ht : c*(π W/2) ≠ ∞ := ENNReal.mul_ne_top hc (ENNReal.div_ne_top (measure_ne_top π W) two_ne_zero)
  have h₁ :=
      hR.risk_le hA (measurable_ratio P K).lintegral_prod_right
        (withDensity_lintegral_ratio_le_bind P K π) (a := S.indicator 1) (b := Sᶜ.indicator 1)
          (measurable_one.indicator hS) (measurable_one.indicator hS.compl)
    (fun x => by by_cases hx : x ∈ S <;> simp [hx]) hz ht
  simp only [lintegral_indicator_one hS,lintegral_indicator_one hS.compl] at h₁
  exact h₁.trans (add_le_add (add_le_add le_rfl (evidence_half_le hW h₀ hc h)) le_rfl)

/-- The mean of the inverse ratio for independent observations. -/
theorem inverse_pi_eq {Q : Measure X} [IsProbabilityMeasure Q] (h : P ≪ Q) (n : ℕ) :
    ∫⁻ x, (Measure.pi fun _ : Fin n => P).rnDeriv (Measure.pi fun _ : Fin n => Q) x ∂Measure.pi (fun _ : Fin n => P) = (∫⁻ x, P.rnDeriv Q x ∂P)^n := by
  have h₁ :=
      (absolutelyContinuous_pi (P := fun _ : Fin n => P) (Q := fun _ : Fin n => Q) fun _ => h).ae_le
        (rnDeriv_pi_ae_eq (P := fun _ : Fin n => P) (Q := fun _ : Fin n => Q) fun _ => h)
  rw [lintegral_congr_ae h₁,lintegral_pi_prod (P := fun _ : Fin n => P) (f := fun _ => P.rnDeriv Q) fun _ => Measure.measurable_rnDeriv _ _,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- If the mean for one observation is at most `1+C/n`, then the mean for `n` observations is at most `exp C`. -/
theorem inverse_pi_le {Q : Measure X} [IsProbabilityMeasure Q] (h : P ≪ Q) {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C) (h₁ : ∫⁻ x, P.rnDeriv Q x ∂P ≤ ENNReal.ofReal (1+C/n)) :
    ∫⁻ x, (Measure.pi fun _ : Fin n => P).rnDeriv (Measure.pi fun _ : Fin n => Q) x ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (Real.exp C) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inverse_pi_eq h]
  refine (pow_le_pow_left h₁ n).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1+C/n)^n ≤ (Real.exp (C/n))^n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C/n)]) n
    _ = Real.exp C := by rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hn'.ne']

end NonparametricBayes.InverseEvidence
end
