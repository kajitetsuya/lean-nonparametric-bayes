/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovSynthesis

/-! # Uniform estimates across the intermediate zone
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equations (20)–(22), PDF pp. 10–11. At the elbow the
frequency power vanishes. The proof includes equality on either
side without division by the vanishing exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries

variable {s p P r a b n k : ℝ}

theorem Balanced.low (h : Balanced s p P r a b) (hn : 0 < n) (hk : k ≤ n^a) :
    √k / √n ≤ n^(-r) := by
  refine (div_le_div_of_nonneg_right (sqrt_le_sqrt hk) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hn.le,← rpow_sub hn,h.2.2.2.1]
  congr 1
  ring

theorem middle_identity (hn : 0 < n) (hP : 0 < P)
    (h : (P-p)/2+eta s p P*a = r*P) :
    ((√n)⁻¹)^(1-p/P)*(n^a)^(-(eta s p P)/P) = n^(-r) := by
  rw [sqrt_eq_rpow,← rpow_neg hn.le,← rpow_mul hn.le,← rpow_mul hn.le,← rpow_add hn]
  congr 1
  field_simp
  linarith

theorem Balanced.middle (h : Balanced s p P r a b) (hn : 0 < n) (hP : 0 < P)
    (hl : n^a ≤ k) (hu : k ≤ n^b) :
    ((√n)⁻¹)^(1-p/P)*k^(-(eta s p P)/P) ≤ n^(-r) := by
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hl
  rcases h.2.2.2.2.2 with ⟨hz,he⟩|⟨hz,he⟩
  · exact (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) hl (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hz) hP.le)) (by positivity)).trans_eq (middle_identity hn hP he)
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hk.le hu (div_nonneg (neg_nonneg.mpr hz) hP.le))
    (by positivity)).trans_eq (middle_identity hn hP he)

theorem Balanced.high (h : Balanced s p P r a b) (hn : 0 < n)
    (he : 0 < residual s p P) (j : ℕ) :
    dyad (j+firstAbove (n^b))^(-residual s p P) ≤
      dyad j^(-residual s p P)*n^(-r) := by
  have hx := zero_lt_one.trans_le (dyad_ge j)
  have hu := above_upper (n^b)
  have hk : 0 < n^b := by positivity
  rw [dyad_mul,mul_rpow hx.le (hk.trans hu).le]
  refine mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_nonpos hk hu.le
    (neg_nonpos.mpr he.le)).trans_eq ?_) (by positivity)
  rw [← rpow_mul hn.le,mul_neg,h.2.2.2.2.1]

theorem levels_le (hb : 0 < b) (hn : 0 < n) (hl : 1 ≤ log n) :
    (firstAbove (n^b):ℝ) ≤ (1+b/log 2)*log n := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  cases hj : firstAbove (n^b) with
  | zero => rw [Nat.cast_zero];have hh := zero_lt_one.trans_le hl;positivity
  | succ j =>
    have he := log_le_log (zero_lt_one.trans_le (dyad_ge j))
      (below_upper (by omega : j < firstAbove (n^b)))
    rw [dyad,log_pow,log_rpow hn] at he
    rw [Nat.cast_succ,add_mul,one_mul,div_mul_eq_mul_div]
    linarith [(le_div_iff₀ ht).mpr he]

theorem bounded_power {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1) :
    x^t ≤ 1+x := by
  rcases le_total x 1 with h|h
  · exact (rpow_le_one hx h ht).trans (by linarith)
  have he := rpow_le_rpow_of_exponent_le h hu
  rw [rpow_one] at he
  linarith

end NonparametricBayes.BesovSeries
