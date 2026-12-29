/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PriorMass

/-! # Higher-order KL neighborhoods and prior witnesses
GV (2017), (8.3) and (8.8), pp. 197 and 199. Kaji (2026), Theorem 2.
The KL and centered-moment budgets need not have the same power.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A centered real-order moment can only be used after finite KL. -/
def InLogRegion (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (k : ℝ) (u v : ℝ≥0∞) : Prop :=
  kl P Q < u ∧ ∃ h : FiniteKL P Q, centeredLogMoment P Q k h < v

theorem inLogRegion_two_iff_inKLRegion {u v : ℝ≥0∞} : InLogRegion P Q 2 u v ↔ InKLRegion P Q u v :=
    Iff.rfl

/-- The first log tail follows from any higher positive tail moment. -/
theorem tailLogMoment_le_of_higher (μ ν : Measure X) {c k : ℝ} (hc : 1 < c) (hk : 1 ≤ k) :
    tailLogMoment μ ν c 1 ≤
      ENNReal.ofReal ((Real.log c)^(k-1))⁻¹ * tailLogMoment μ ν c k := by
  have hp := Real.log_pos hc
  have hh := inv_pos.mpr (Real.rpow_pos_of_pos hp (k-1))
  by_cases h : μ ≪ ν
  · rw [tailLogMoment_of_ac h, tailLogMoment_of_ac h,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_tailEvent μ ν c)] with x hx
    change Real.log c < llr μ ν x at hx
    have hl := hp.trans hx
    rw [Real.rpow_one, ← ENNReal.ofReal_mul hh.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    calc
      _ ≤ llr μ ν x * llr μ ν x ^ (k-1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hx.le (sub_nonneg.mpr hk)) hl.le
      _ = _ := by rw [Real.rpow_sub_one hl.ne',mul_div_cancel₀ _ hl.ne']
  rw [tailLogMoment_of_not_ac h, tailLogMoment_of_not_ac h,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hh).ne']

theorem inLogRegion_of_tail {c k : ℝ} (hc : 1 < c) (hk : 2 ≤ k) {r t u v : ℝ≥0∞}
    (hh : hellingerSq P Q ≤ r) (ht : tailLogMoment P Q c k ≤ t)
    (hu : ENNReal.ofReal (klUpperCoeff c) * r +
      ENNReal.ofReal ((Real.log c)^(k-1))⁻¹ * t < u)
    (hv : ENNReal.ofReal ((2:ℝ)^k) *
      (ENNReal.ofReal (variationUpperCoeff c k) * r + t) < v) :
    InLogRegion P Q k u v := by
  have h₁ : 1 ≤ k := by linarith
  have h := lt_of_le_of_lt ((kl_le_hellinger_add_tailLogMoment (μ := P) (ν := Q) hc).trans
    (add_le_add (mul_le_mul' le_rfl hh)
      ((tailLogMoment_le_of_higher P Q hc h₁).trans (mul_le_mul' le_rfl ht)))) hu
  have hf : FiniteKL P Q := h.trans_le le_top
  refine ⟨h,hf,lt_of_le_of_lt ((centeredLogMoment_le_two_rpow_logMoment P Q hk hf).trans ?_) hv⟩
  exact mul_le_mul' le_rfl ((logMoment_le_hellinger_add_tailLogMoment hc hk).trans
    (add_le_add (mul_le_mul' le_rfl hh) ht))

end NonparametricBayes
