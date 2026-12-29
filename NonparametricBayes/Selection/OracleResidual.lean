/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleCovers

/-! # Converting residual prior ratios to the evidence scale
GV (2017), (10.8), p. 273, and Remark 10.4, p. 274.
A smaller oracle mass than the full witness is permitted.
Sieve complements and more complex inner balls use the
same normalization and can be controlled separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes

theorem inv_witnessBudget_mul_eq {u w : ℝ≥0∞} (hw : 0 < w) (hf : w ≠ ∞) (t : ℝ) :
    (witnessBudget t w)⁻¹*u = 2 * (ENNReal.ofReal (exp (2*t)) * (u/w)) := by
  have hp := witnessBudget_ne_zero hw hf t
  have ht : witnessBudget t w ≠ ∞ := by unfold witnessBudget;finiteness
  have he : witnessBudget t w * 2 * ENNReal.ofReal (exp (2*t)) = w := by
    have hh : ENNReal.ofReal (w.toReal/2)*2 = w := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity),
        div_mul_cancel₀ _ two_ne_zero,ENNReal.ofReal_toReal hf]
    rw [witnessBudget,mul_assoc _ (ENNReal.ofReal (w.toReal/2)),hh,
      mul_comm _ w,mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      show -(t+t)+2*t = 0 by ring,exp_zero,ENNReal.ofReal_one,mul_one]
  calc
    _ = (witnessBudget t w)⁻¹ * (w * (u/w)) := by
      rw [div_eq_mul_inv,mul_left_comm w,ENNReal.mul_inv_cancel hw.ne' hf,mul_one]
    _ = _ := by
      conv_lhs => rhs; lhs; rw [← he]
      rw [← mul_assoc,← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hp ht,one_mul,
        mul_assoc]

theorem tendsto_oracle_charge_zero {t : ℕ → ℝ} {u v a w : ℕ → ℝ≥0∞}
    (hw : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ w n ∧ w n ≠ ∞)
    (hu : Tendsto (fun n => ENNReal.ofReal (exp (2*t n)) * (u n/a n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => ENNReal.ofReal (exp (2*t n)) * (v n/a n)) atTop (𝓝 0)) :
    Tendsto (fun n => (witnessBudget (t n) (w n))⁻¹*(u n+v n)) atTop (𝓝 0) := by
  have ht := hu.add hv
  rw [zero_add] at ht
  have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
    (Or.inl (by norm_num)) ht (Or.inr (by finiteness))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw] with n hn
  rw [inv_witnessBudget_mul_eq (hn.1.trans_le hn.2.1) hn.2.2,← mul_add]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  simp only [div_eq_mul_inv,← add_mul]
  exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hn.2.1)

theorem tsum_measure_oracleResidual_le {Θ I : Type*} [MeasurableSpace Θ]
    (ν : I → Measure Θ) (S : I → Set Θ) (d : Θ → ℝ) (M H ε : ℝ) (x : I → ℝ) :
    (∑' i, ν i (oracleResidual (S i) d M H ε (x i))) ≤
      (∑' i, ν i (S i)ᶜ) +
        ∑' i, if √H*ε < x i then ν i {θ | θ ∈ S i ∧ d θ ≤ M*x i} else 0 := by
  rw [← tsum_add]
  refine tsum_le_tsum fun i => ?_
  unfold oracleResidual
  split
  · exact measure_union_le _ _
  simp

end NonparametricBayes
