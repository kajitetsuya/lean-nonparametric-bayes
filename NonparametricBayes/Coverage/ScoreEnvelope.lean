/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MarginalTerm

/-! # Summable errors in the likelihood and score
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6 and (A.1), p. 35. For nonnegative squared data, the residuals are bounded by squared prior odds times one plus the squared data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
variable {u z n : ℝ} {k : Seq}

theorem shrink_range (hu : 0 ≤ u) : 0 ≤ shrink u ∧ shrink u < 1 ∧ shrink u ≤ u := by
  rw [shrink]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),
    div_le_self hu (by linarith)⟩

theorem shrink_le_log_and_log_one_add_le (hu : 0 ≤ u) : shrink u ≤ log (1+u) ∧ log (1+u) ≤ u := by
  have hh : 0 < 1+u := by positivity
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at ht
  have he : shrink u = 1-(1+u)⁻¹ := by rw [shrink];field_simp;ring
  constructor <;> linarith [log_le_sub_one_of_pos hh]

theorem shrink_error (hu : 0 ≤ u) :
    u-shrink u ≤ u^2 ∧ 0 ≤ u-width u ∧ u-width u ≤ 2*u^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := shrink_range hu
  have hx : u-shrink u ≤ u^2 := by
    have he : u-shrink u = u*shrink u := by unfold shrink;field_simp;ring
    rw [he,sq]
    exact mul_le_mul_of_nonneg_left h₂ hu
  unfold width
  exact ⟨hx,by nlinarith,by nlinarith⟩

theorem error_le (hu : 0 ≤ u) (hz : 0 ≤ z) :
    |(shrink u*z-log (1+u))/2-u*((z-1)/2)| ≤ u^2*(1+2*z) := by
  have hh := mul_le_mul_of_nonneg_right (shrink_error hu).1 hz
  have he := mul_le_mul_of_nonneg_right (shrink_range hu).2.2 hz
  rw [abs_le]
  constructor <;> linarith
      [(shrink_le_log_and_log_one_add_le hu).1,(shrink_le_log_and_log_one_add_le hu).2,
        (shrink_error hu).1,
    mul_nonneg (sq_nonneg u) hz,sq_nonneg u]

theorem score_error_le (hu : 0 ≤ u) (hz : 0 ≤ z) :
    |shrink u-width u*z-u*(1-z)| ≤ u^2*(1+2*z) := by
  obtain ⟨h₁,h₂,h₃⟩ := shrink_error hu
  rw [abs_le]
  constructor <;> linarith [mul_nonneg h₂ hz,mul_le_mul_of_nonneg_right h₃ hz,
    (shrink_range hu).2.2,mul_nonneg (sq_nonneg u) hz,sq_nonneg u]

def scoreCost (k : Seq) (n : ℝ) (y : Seq) (i : ℕ) :=
  (1+log (freq i))*amplitude k n i^2*(1+2*(n*y i^2))

theorem odds_nonneg_and_odds_le_amplitude (k : Seq) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ odds k n a i ∧ odds k n a i ≤ amplitude k n i := by
  have hi := zero_lt_one.trans_le (freq_ge i)
  have hu : 0 ≤ amplitude k n i := by unfold amplitude;positivity
  exact ⟨mul_nonneg hu (damp_mem_Icc_zero ha i).1,
      mul_le_of_le_one_right hu (damp_mem_Icc_zero ha i).2⟩

end NonparametricBayes.AdaptiveCredibleBall
