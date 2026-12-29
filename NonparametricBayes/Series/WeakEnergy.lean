/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SharpExceptions

/-! # Tail energy at the statistical cutoff
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. Both the Sobolev tail and the
additional flat allowance fit inside the squared target rate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {β d E : ℝ} {n : ℕ} {g : ℕ → ℝ}

theorem paid_prefix_eq (j : ℕ) (u : ℝ) :
    (∑' i : ℕ, if i < j then ENNReal.ofReal u else 0) = ENNReal.ofReal (j*u) := by
  rw [tsum_eq_sum (s := Finset.range j) (fun i hi => ite_eq_right
    (mt Finset.mem_range.mpr hi)),Finset.sum_congr rfl (fun i hi => ite_eq_left
      (Finset.mem_range.mp hi)),Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem weak_truth_energy_le (hb : 0 < β)
    (hn : 0 < n) (hl : 0 < log n) (hx : 1 ≤ logDimension β d n)
    (he : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E) :
    highEnergy (Finset.range (sobWindow β d n)) g ≤
      ENNReal.ofReal (sharpRate β d n)*ENNReal.ofReal E := by
  have hp := zero_lt_one.trans_le hx
  refine le_trans ?_ (mul_le_mul' le_rfl he)
  rw [← ENNReal.tsum_mul_left,sharpRate_eq hn hl]
  refine tsum_le_tsum fun i => ?_
  split
  · exact bot_le
  next hi =>
    have hu : sobWindow β d n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have hv : logDimension β d n ≤ (i:ℝ)+1 := (Nat.le_ceil _).trans
      ((Nat.cast_le.mpr hu).trans (le_add_of_nonneg_right zero_le_one))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc,rpow_neg hp.le,← div_eq_inv_mul]
    exact le_mul_of_one_le_left (sq_nonneg _)
      ((one_le_div (by positivity)).mpr (rpow_le_rpow hp.le hv (by positivity)))

theorem weak_tolerance_energy_le (hb : 0 < β) (hd : 0 < d)
    (hn : 0 < n) (hl : 1 ≤ log n) (hx : 1 ≤ logDimension β d n) :
    highEnergy (Finset.range (sobWindow β d n)) (tolerance β n) ≤
      ENNReal.ofReal (sharpRate β d n) * ENNReal.ofReal (1+1/(2*β)) := by
  let J := sobWindow β d n
  have hp := zero_lt_one.trans_le hx
  have hj : 0 < J := Nat.ceil_pos.mpr hp
  have he : logDimension β d n ≤ J := Nat.le_ceil _
  have hr : 0 < log n := by linarith
  let F (i : ℕ) := if i < n then ENNReal.ofReal ((flatWidth β n)^2) else 0
  let G (i : ℕ) := if i < J then 0 else ENNReal.ofReal ((freq i)^(-(2*β)-1))
  have hu : (∑' i, F i) ≤ ENNReal.ofReal (sharpRate β d n) := by
    unfold F
    rw [paid_prefix_eq]
    exact ENNReal.ofReal_le_ofReal (sq_flatWidth_le_sharpRate hb hn hl hd)
  have hv : (∑' i, G i) ≤ ENNReal.ofReal (sharpRate β d n/(2*β)) := by
    refine (tsum_le (by positivity : 0 < 2*β) J hj G (fun i hi => ite_eq_left hi)
      (fun i hi => (ite_eq_right (not_lt.mpr hi)).le)).trans ?_
    rw [sharpRate_eq hn hr]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (rpow_le_rpow_of_nonpos hp he (by linarith)) (by positivity))
  refine le_trans (b := (∑' i, F i)+(∑' i, G i)) ?_ ((add_le_add hu hv).trans_eq ?_)
  · rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    by_cases hi : i < J
    · rw [ite_eq_left (Finset.mem_range.mpr hi)]
      exact bot_le
    rw [ite_eq_right (mt Finset.mem_range.mp hi)]
    unfold G
    rw [ite_eq_right hi]
    exact ofReal_sq_tolerance_le β n i
  rw [sharpRate_eq hn hr,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NonparametricBayes.HeavyTailedSeries
