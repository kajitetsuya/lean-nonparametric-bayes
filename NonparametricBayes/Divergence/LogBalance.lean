/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PowerCutoff
public import NonparametricBayes.Divergence.LogCutoff

/-! # Logarithmic comparison under a likelihood moment bound
GV (2017), Lemma B.2, pp. 518–519. Both the geometric radius and the
moment budget can be upper bounds. The second measure need not have unit mass.
-/
@[expose] public section
open MeasureTheory Set Real InformationTheory
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem balanced_log_bounds (h : P ≪ Q) {d A b z : ℝ}
    (hd : 0 ≤ d) (hh : hellingerSq P Q ≤ ENNReal.ofReal d)
    (hm : (∫⁻ x, ENNReal.ofReal (exp (b * llr P Q x)) ∂P) ≤ ENNReal.ofReal A)
    (hz : 1 ≤ z) (hb : 2 ≤ b*z) (he : exp (-(b*z)) * A ≤ d) :
    kl P Q ≤ ENNReal.ofReal ((2+2*z)*d) ∧
    logMoment P Q 2 ≤ ENNReal.ofReal (((2+z)^2 + z^2)*d) := by
  have hp : 0 < z := by linarith
  have h1 := tailLogMoment_balance_le h hm hp (by norm_num : (0:ℝ) ≤ 1) (by linarith) he
  have h2 := tailLogMoment_balance_le h hm hp (by norm_num : (0:ℝ) ≤ 2) hb he
  rw [Real.rpow_one] at h1
  rw [Real.rpow_two] at h2
  constructor
  · refine (kl_le_two P Q hz).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hh zero_le) h1).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · refine (second_log_cutoff_le P Q hp.le).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hh zero_le) h2).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      add_mul]

/-- Translate finite corrected divergence to the signed likelihood integral. -/
theorem integrable_llr_of_kl_bound {u : ℝ} (hu : 0 ≤ u) (h : kl P Q ≤ ENNReal.ofReal u) :
    Integrable (llr P Q) P ∧
    (∫ x, llr P Q x ∂P) ≤ u + P.real univ - Q.real univ := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [kl,toReal_klDiv ha hi,ENNReal.toReal_ofReal hu] at hh
  exact ⟨hi,by linarith⟩

/-- The threshold exp (−2) works simultaneously for all positive exponents,
using a cutoff of at least one on the log scale. -/
theorem logarithmic_comparison (h : P ≪ Q) {r A b : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hs : r^2 ≤ exp (-2) * A)
    (hh : hellingerSq P Q ≤ ENNReal.ofReal (r^2))
    (hm : (∫⁻ x, ENNReal.ofReal (exp (b * llr P Q x)) ∂P) ≤ ENNReal.ofReal A) :
    let D := 1 + (max 0 (-log r) + max 0 (log A))/b
    Integrable (llr P Q) P ∧
    (∫ x, llr P Q x ∂P) ≤ 4 * r^2 * D + P.real univ - Q.real univ ∧
    logMoment P Q 2 ≤ ENNReal.ofReal (13 * r^2 * D^2) := by
  intro D
  have hA : 0 < A := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : 0 < r^2) hs) (exp_pos _).le
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (exp_pos _).ne' hA.ne',Real.log_exp,Real.log_pow,Nat.cast_ofNat] at hl
  let z := 1 + (log A - 2*log r)/b
  have he : b*z = b + (log A - 2*log r) := by unfold z; field_simp
  have hz : 1 ≤ z := by nlinarith
  have hu : z ≤ 2*D := by
    unfold z D
    field_simp
    linarith [le_max_right (0:ℝ) (-log r), le_max_right (0:ℝ) (log A), le_max_left (0:ℝ) (log A)]
  have hd : 1 ≤ D := by unfold D; exact le_add_of_nonneg_right (by positivity)
  have hbal : exp (-(b*z)) * A ≤ r^2 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (exp_pos _).ne' hA.ne',
      Real.log_exp,Real.log_pow,Nat.cast_ofNat]
    linarith
  obtain ⟨hk,hv⟩ := balanced_log_bounds h (sq_nonneg r) hh hm hz (by linarith : 2 ≤ b*z) hbal
  have hz' : 0 < z := by linarith
  have hK := integrable_llr_of_kl_bound (by positivity : 0 ≤ (2+2*z)*r^2) hk
  refine ⟨hK.1,hK.2.trans ?_,hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · linarith [mul_le_mul_of_nonneg_right (show 2+2*z ≤ 4*D by
      unfold z D
      field_simp
      linarith [le_max_right (0:ℝ) (-log r), le_max_right (0:ℝ) (log A),
        le_max_left (0:ℝ) (log A)]) (sq_nonneg r)]
  · have hs' : 2+z ≤ 3*D := by
      unfold z D
      field_simp
      linarith [le_max_right (0:ℝ) (-log r), le_max_right (0:ℝ) (log A),
        le_max_left (0:ℝ) (log A),le_max_left (0:ℝ) (-log r)]
    have hh' : (2+z)^2+z^2 ≤ 13*D^2 := by
      nlinarith [pow_le_pow_left₀ (by linarith) hs' 2, pow_le_pow_left₀ (by linarith) hu 2]
    linarith [mul_le_mul_of_nonneg_right hh' (sq_nonneg r)]

end NonparametricBayes
