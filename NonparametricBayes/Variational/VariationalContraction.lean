/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.VariationalTails
public import NonparametricBayes.Variational.RenyiRisk

/-! # Variational contraction under tests and prior thickness
Zhang and Gao, Convergence rates of variational posterior distributions,
arXiv:1712.02519, Theorem 2.1, PDF p. 6. Set m = n ε², δ = ρ−1,
and s = n r² for a test at radius r. Condition (C3) is expressed
as a bound on the defining exponential moment under the truth.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R Q : Kernel X Θ} [IsMarkovKernel R] [IsMarkovKernel Q]

theorem variational_contraction (hR : IsPosterior π K R)
    {L : Θ → ℝ≥0∞} (hL : Measurable L) {W : Set Θ} (hW : MeasurableSet W)
    {m C c₁ c₂ c₃ δ : ℝ} (hm : 0 ≤ m) (h1 : 0 < c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hd : 0 < δ) (hc : c₂+c₃+2 ≤ C)
    (ht : ∀ s > m, ∃ S : Set Θ, π Sᶜ ≤ ENNReal.ofReal (Real.exp (-(C*s))) ∧
      Testable P K ({θ | ENNReal.ofReal (c₁*s) ≤ L θ} ∩ S)
        (ENNReal.ofReal (Real.exp (-(C*s)))) (ENNReal.ofReal (Real.exp (-(C*s)))))
    (hp : ENNReal.ofReal (Real.exp (-(c₂*m))) ≤ π W)
    (hr : ∀ θ ∈ W, P ≪ K θ ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P (K θ) x)) ∂P) ≤
        ENNReal.ofReal (Real.exp (δ*(c₃*m))))
    (V : Set (Measure Θ)) (hQ : ∀ᵐ x ∂P, ∀ q ∈ V, klDiv (Q x) (R x) ≤ klDiv q (R x)) :
    (∫⁻ x, ∫⁻ θ, L θ ∂Q x ∂P) ≤ ENNReal.ofReal (c₁*m) + ENNReal.ofReal (c₁*(2+2/δ)) *
      ((⨅ q ∈ V, ∫⁻ x, klDiv q (R x) ∂P) + expTailConstant 4) := by
  have hb : ENNReal.ofReal (c₁*(2+2/δ)) ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩
  refine variational_loss_le_of_tails hL hb (by norm_num : (1:ℝ≥0∞) ≤ 4) ?_ V hQ
  intro k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let s := m + (2+2/δ)*k
  have hs : m < s := lt_add_of_pos_right _ (by positivity)
  have hs' := hm.trans hs.le
  have hsk : 2*k ≤ s := by
    unfold s
    nlinarith [show 0 ≤ (2/δ)*(k:ℝ) by positivity]
  have hu : 2*k ≤ δ*s := by
    unfold s
    field_simp
    nlinarith
  obtain ⟨S,hS,hT⟩ := ht s hs
  have he : ENNReal.ofReal (c₁*m) + ENNReal.ofReal (c₁*(2+2/δ))*k = ENNReal.ofReal (c₁*s) := by
    unfold s
    rw [mul_add c₁ m,← mul_assoc c₁ (2+2/δ),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ c₁*(2+2/δ)),ENNReal.ofReal_natCast]
  simp_rw [he,neg_mul]
  refine hR.renyi_risk_le (measurableSet_le measurable_const hL) hW hd hp hr
    (t := c₃*m+s) ?_ ?_ ?_ hS hT
  · rwa [add_sub_cancel_left]
  · nlinarith [mul_le_mul_of_nonneg_right hc hs']
  · nlinarith [mul_le_mul_of_nonneg_right hc hs',mul_le_mul_of_nonneg_left hs.le h2,
      mul_le_mul_of_nonneg_left hs.le h3]

end NonparametricBayes
