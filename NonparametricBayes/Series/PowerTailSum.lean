/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.FrequencyRisk
public import Mathlib.Analysis.PSeries

/-! # A telescoping bound for real power tails
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. A pointwise comparison of two
successive powers gives the integral bound directly, including
noninteger exponents.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

theorem next_power_bound {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    (x+1)^(-s-1) ≤ x^(-s)/s - (x+1)^(-s)/s := by
  have hy : 0 < x+1 := by positivity
  have hl : 1/(x+1) ≤ -log (x/(x+1)) := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
    have he : 1/(x+1)+x/(x+1) = 1 := by field_simp;ring
    linarith
  have ht : s/(x+1)+1 ≤ (x/(x+1))^(-s) := by
    rw [rpow_def_of_pos (by positivity)]
    rw [show s/(x+1)=s*(1/(x+1)) by ring]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hl hs.le] :
      s*(1/(x+1))+1 ≤ log (x/(x+1))*(-s)+1) (add_one_le_exp _)
  rw [div_rpow hx.le hy.le] at ht
  have hh := (le_div_iff₀ (by positivity)).mp ht
  rw [rpow_sub hy,rpow_one,← sub_div,le_div_iff₀ hs]
  rw [add_mul,one_mul,div_mul_eq_mul_div] at hh
  rw [div_mul_eq_mul_div,mul_comm _ s]
  linarith

theorem power_tail_sum {s : ℝ} (hs : 0 < s) (J : ℕ) (hj : 0 < J)
    (w : ℕ → ℝ≥0∞) (hz : ∀ i < J, w i = 0)
    (hh : ∀ i ≥ J, w i ≤ ENNReal.ofReal (((i:ℝ)+1)^(-s-1))) :
    (∑' i, w i) ≤ ENNReal.ofReal ((J:ℝ)^(-s)/s) := by
  let P (i : ℕ) := ((max J i:ℕ):ℝ)^(-s)/s
  have he (i) : w i ≤ ENNReal.ofReal (P i-P (i+1)) ∧ 0 ≤ P i-P (i+1) := by
    by_cases hi : i < J
    · simp only [hz i hi,P,max_eq_left hi.le,max_eq_left (show i+1 ≤ J from hi)]
      simp
    have hu : J ≤ i := le_of_not_gt hi
    have hx := next_power_bound (by exact_mod_cast (hj.trans_le hu) : 0 < (i:ℝ)) hs
    simp only [P,max_eq_right hu,max_eq_right (show J ≤ i+1 by omega),Nat.cast_add,Nat.cast_one]
    exact ⟨(hh i hu).trans (ENNReal.ofReal_le_ofReal hx),le_trans (by positivity) hx⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => (Finset.sum_le_sum fun i _ => (he i).1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (he i).2),Finset.sum_range_sub']
  refine ENNReal.ofReal_le_ofReal ((sub_le_self _ (show 0 ≤ P n by unfold P;positivity)).trans_eq ?_)
  simp [P]

theorem high_energy_decay {β : ℝ} (hb : 0 < β) {J : ℕ} (hj : 0 < J)
    {w : ℕ → ℝ} (hs : ∀ i ≥ J, |w i| ≤ ((i:ℝ)+1)^(-(1/2+β))) :
    highEnergy (Finset.range J) w ≤ ENNReal.ofReal ((J:ℝ)^(-(2*β))/(2*β)) := by
  refine power_tail_sum (by positivity) J hj _
    (fun i hi => by simp [hi]) ?_
  intro i hi
  rw [ite_eq_right (show i ∉ Finset.range J by simp [hi])]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hs i hi) 2
  rw [sq_abs,← rpow_mul_natCast (by positivity)] at hh
  exact hh.trans_eq (by congr 1;push_cast;ring)

end NonparametricBayes.HeavyTailedSeries
