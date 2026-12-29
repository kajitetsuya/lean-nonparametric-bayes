/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ReciprocalPartition

/-! # An integer prefix satisfying the printed sampling inequality
Rosa, arXiv:2512.20503v1, Theorem 3. Choose the largest level affordable at a price
strictly between the printed condition and full coverage.
All inequalities are eventual, including the lower size bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

def price (t : ℕ) := 9000*(t:ℝ)^2*log t

theorem tendsto_price_large : Tendsto price atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp h)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change log n ≤ 9000*(n:ℝ)^2*log n
  exact le_mul_of_one_le_left (log_nonneg hp) (by nlinarith)

theorem exists_lt_price (n : ℕ) : ∃ t, (n:ℝ) < price t :=
  (tendsto_price_large.eventually (eventually_gt_atTop _)).exists

/-- The largest prefix length whose price is at most `n`. -/
def level (n : ℕ) := Nat.find (exists_lt_price n) - 1

theorem price_le_and_lt_price (n : ℕ) :
    price (level n) ≤ n ∧ (n:ℝ) < price (level n+1) := by
  have h : (n:ℝ) < price (Nat.find (exists_lt_price n)) := Nat.find_spec (exists_lt_price n)
  have hp : Nat.find (exists_lt_price n) ≠ 0 := by
    intro he
    rw [he] at h
    simp [price] at h
    exact h.not_ge (Nat.cast_nonneg _)
  unfold level
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
  exact ⟨le_of_not_gt (Nat.find_min (exists_lt_price n) (by omega)),h⟩

theorem tendsto_level : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨b,hb⟩ := ((Set.finite_Iic t).image price).bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop b)] with n hn
  by_contra! h
  exact (price_le_and_lt_price n).2.not_ge
    ((hb (Set.mem_image_of_mem price (show level n+1 ∈ Set.Iic t from h))).trans hn)

theorem price_le {t : ℕ} (ht : 1000 ≤ (t:ℝ)) (hl : 1000 ≤ log t) :
    price (t+1) ≤ 9300*(t:ℝ)^2*log t := by
  have hp : 0 < (t:ℝ) := by linarith
  have h₁ : (t:ℝ)+1 ≤ 1001/1000*t := by linarith
  have h₂ : log ((t:ℝ)+1) ≤ 101/100*log t := by
    have h := log_le_log (by positivity : 0 < (t:ℝ)+1)
      (show (t:ℝ)+1 ≤ 2*t by linarith)
    rw [log_mul (by norm_num) hp.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [price,Nat.cast_add_one]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num : (0:ℝ) ≤ 9000)) h₂
    (log_nonneg (by linarith)) (by positivity)).trans ?_
  linarith [mul_nonneg (sq_nonneg (t:ℝ)) (log_nonneg (by linarith : 1 ≤ (t:ℝ)))]

theorem mul_log_le_price {t : ℕ} (ht : 1000 ≤ (t:ℝ)) (hl : 1000 ≤ log t) :
    0.8*(100*t:ℝ)*(100*t+1)*log (100*(t:ℝ)) ≤ price t := by
  have hp : 0 < (t:ℝ) := by linarith
  have h : log (100*(t:ℝ)) ≤ 11/10*log t := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (show 100*(t:ℝ)+1 ≤ 101*t by linarith) (by positivity : 0 ≤ 0.8*(100*t:ℝ))) h
    (log_nonneg (by linarith)) (by positivity)).trans ?_
  unfold price
  linarith [mul_nonneg (sq_nonneg (t:ℝ)) (log_nonneg (by linarith : 1 ≤ (t:ℝ)))]

theorem feasible :
    ∀ᶠ n in atTop, let m := (level n:ℝ)
    0 < m ∧ 0.8*(100*m)*(100*m+1)*log (100*m) ≤ n ∧
      (n:ℝ) ≤ 9300*m^2*log m := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_level
  filter_upwards [h.eventually (eventually_ge_atTop 1000),
    (tendsto_log_atTop.comp h).eventually (eventually_ge_atTop 1000)] with n hn hl
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1000) hn,
    (mul_log_le_price hn hl).trans (price_le_and_lt_price n).1,
    (price_le_and_lt_price n).2.le.trans (price_le hn hl)⟩

end NonparametricBayes.UnseenBasis
