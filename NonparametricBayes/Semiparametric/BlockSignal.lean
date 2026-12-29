/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ScaleDefect

/-! # Relating expanded frequencies to lower precisions
GV (2017), Theorem 12.17(iv), pp. 386–387. In a block of size k the frequency is between one half and one times the rescaled frequency.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

variable {r : ℝ} {b k i s : ℕ}

theorem signal_eq (r : ℝ) (k n i : ℕ) :
    signal r k n i = n/((k:ℝ)*(i+1))^(2*r) := by
  unfold signal
  rw [neg_mul,rpow_neg (by positivity),← div_eq_mul_inv,div_div,
    mul_rpow (by positivity) (by positivity)]
  rw [mul_comm (((i:ℝ)+1)^(2*r))]

theorem block_signal_bounds (hr : 0 < r) (hk : 0 < k) (hi : 0 < i) (hs : s < k) (n : ℕ) :
    signal r k n i ≤ signal r 1 n (k*i+s) ∧
    signal r 1 n (k*i+s) ≤ 2^(2*r)*signal r k n i := by
  let x := (k:ℝ)*(i+1)
  let y := (↑(k*i+s:ℕ):ℝ)+1
  have hx : 0 < x := by unfold x;positivity
  have hy : 0 < y := by unfold y;positivity
  have hxy : y ≤ x := by
    unfold x y
    push_cast
    linarith [show (s:ℝ)+1 ≤ k by exact_mod_cast hs]
  have hyx : x ≤ 2*y := by
    unfold x y
    push_cast
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast hi]
  rw [signal_eq,signal_eq,Nat.cast_one,one_mul]
  refine ⟨div_le_div_of_nonneg_left (by positivity) (by positivity)
    (rpow_le_rpow hy.le hxy (by positivity)),?_⟩
  have hh := rpow_le_rpow hx.le hyx (show 0 ≤ 2*r by positivity)
  rw [mul_rpow (by norm_num) hy.le] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq (by ring)

theorem two_mul_signal_le_signal (hb : 2 ≤ (b:ℝ)^(2*r)) (k n i : ℕ) :
    2*signal r (k*b) n i ≤ signal r k n i := by
  rw [signal_mul,← mul_div_assoc,div_le_iff₀ (by linarith)]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hb (signal_nonneg _ _ _ _))

theorem block_charge_le (hr : 0 < r) (hb : 2 ≤ (b:ℝ)^(2*r)) (hk : 0 < k)
    (hi : 0 < i) (hs : s < k) (n : ℕ) :
    defect (signal r 1 n (k*i+s)) ≤
      2*2^(2*r)*(fit (signal r k n i) - fit (signal r (k*b) n i)) := by
  obtain ⟨h₁,h₂⟩ := block_signal_bounds hr hk hi hs n
  exact defect_charge_le (signal_nonneg _ _ _ _) h₁ (by positivity) h₂
    (signal_nonneg _ _ _ _) (two_mul_signal_le_signal hb k n i)

end NonparametricBayes.WhiteNoise
