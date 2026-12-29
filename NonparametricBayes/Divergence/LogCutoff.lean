/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogCutoffScalar
public import NonparametricBayes.Hellinger.KLBounds

/-! # Hellinger control with a unit log-tail coefficient
GV (2017), Lemma B.2, pp. 518–519. Strict tails and finite measures.
-/
@[expose] public section
open MeasureTheory Real InformationTheory
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Integrate a scalar likelihood comparison. No moment finiteness is required. -/
theorem cutoff_integral_le (h : P ≪ Q) {C L k : ℝ} (f : ℝ → ℝ) (hC : 0 ≤ C)
    (hlo : ∀ x : ℝ, 0 ≤ x → log x ≤ L → f x ≤ C * (√x - 1)^2)
    (hhi : ∀ x : ℝ, 0 ≤ x → L < log x → f x ≤ x * (log x)^k) :
    (∫⁻ z, ENNReal.ofReal (f (P.rnDeriv Q z).toReal) ∂Q) ≤
      ENNReal.ofReal C * hellingerSq P Q + tailLogMoment P Q (exp L) k := by
  have hm : Measurable (fun z => ENNReal.ofReal C *
      ENNReal.ofReal ((√(P.rnDeriv Q z).toReal - 1)^2)) := by fun_prop
  rw [hellingerSq_eq_lintegral_of_ac h, tailLogMoment_eq_lintegral_density h,
    Real.log_exp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hm]
  apply lintegral_mono
  intro z
  simp only [← ENNReal.ofReal_mul hC]
  split_ifs with hz
  · exact le_add_left (ENNReal.ofReal_le_ofReal (hhi _ ENNReal.toReal_nonneg hz))
  rw [add_zero]
  exact ENNReal.ofReal_le_ofReal (hlo _ ENNReal.toReal_nonneg (le_of_not_gt hz))

theorem kl_le_of_scalar (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hs : ∀ x : ℝ, 0 ≤ x → log x ≤ L → klFun x ≤ C * (√x - 1)^2) :
    kl P Q ≤ ENNReal.ofReal C * hellingerSq P Q + tailLogMoment P Q (exp L) 1 := by
  by_cases h : P ≪ Q
  · rw [kl, klDiv_eq_lintegral_klFun_of_ac h]
    refine cutoff_integral_le h klFun hC hs ?_
    intro x hx hu
    rw [Real.rpow_one, klFun]
    have hh : 1 ≤ x := le_of_not_gt fun hx' =>
      (hL.trans_lt hu).not_ge (Real.log_nonpos hx hx'.le)
    linarith
  simp [tailLogMoment_of_not_ac h]

theorem kl_le_two (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {L : ℝ} (hL : 1 ≤ L) :
    kl P Q ≤ ENNReal.ofReal (2+L) * hellingerSq P Q + tailLogMoment P Q (exp L) 1 :=
  kl_le_of_scalar P Q (by linarith) (by linarith)
    (fun _ hx hc => klFun_log_cutoff_le hx hL hc)

theorem second_log_cutoff_le (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {L : ℝ} (hL : 0 ≤ L) :
    logMoment P Q 2 ≤ ENNReal.ofReal ((2+L)^2) * hellingerSq P Q +
      tailLogMoment P Q (exp L) 2 := by
  by_cases h : P ≪ Q
  · rw [logMoment_eq_lintegral_density h]
    simp only [llr, Real.rpow_two, sq_abs]
    refine cutoff_integral_le h (fun x => x * (log x)^2) (sq_nonneg _) ?_ ?_
    · exact fun _ hx hc => log_square_cutoff_le hx hL hc
    · intro x _ _
      rw [Real.rpow_two]
  simp [tailLogMoment_of_not_ac h]

/-- Includes the endpoint ε = 2/5. The tail is strict in both bounds. -/
theorem small_epsilon_bounds (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 2/5) :
    kl P Q ≤ ENNReal.ofReal (1+2*log ε⁻¹) * hellingerSq P Q + tailLogMoment P Q ε⁻¹ 1 ∧
    logMoment P Q 2 ≤ ENNReal.ofReal (12+2*(log ε⁻¹)^2) * hellingerSq P Q +
      tailLogMoment P Q ε⁻¹ 2 := by
  have he : log (5/2) ≤ log ε⁻¹ := Real.log_le_log (by norm_num)
    ((le_inv_comm₀ (by norm_num) hp).mpr (by norm_num; linarith))
  have hn := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5/2)).trans he
  have h := kl_le_of_scalar P Q (show 0 ≤ 1+2*log ε⁻¹ by positivity) hn
    (fun _ hx hc => klFun_epsilon_le hx he hc)
  have h' := second_log_cutoff_le P Q hn
  rw [Real.exp_log (inv_pos.mpr hp)] at h h'
  exact ⟨h,h'.trans (add_le_add_left (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (log ε⁻¹-2)])) _) _)⟩

end NonparametricBayes
