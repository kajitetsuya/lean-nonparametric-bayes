/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeChain

/-! # A continuous modulus from fine-grid estimates
GV (2017), Theorem 12.5, pp. 366–367, All constants here are explicit. Only pointwise continuity is needed for the chaining limit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {f : UnitTime → ℝ} {n : ℕ}

theorem GridControl.modulus_le (hg : GridControl f n) (hn : 256 ≤ n)
    (hc : Continuous f) (s t : UnitTime) {δ : ℝ} (hd : |(s:ℝ)-t| ≤ δ) :
    |f s-f t| ≤ 68*√(log n)*√(δ+2/n) := by
  have hn' : 0 < n := by omega
  have h₁ := below_gap_bounds hn' s
  have h₂ := below_gap_bounds hn' t
  have h₃ : |(below n s:ℝ)-below n t| ≤ δ+2/n := by
    have he : (2:ℝ)/n = 1/n+1/n := by ring
    rw [he]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hd).1,h₁.2,h₂.1],
      by linarith [(abs_le.mp hd).2,h₁.1,h₂.2]⟩
  have hd₀ := (abs_nonneg _).trans hd
  have hu : 1/(n:ℝ) ≤ δ+2/n := by
    have he : (2:ℝ)/n = 1/n+1/n := by ring
    rw [he]
    linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  have hm : meshRate n ≤ √(log n)*√(δ+2/n) := by
    have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (sqrt_nonneg (log n))
    rw [sqrt_div zero_le_one,sqrt_one] at he
    simpa [meshRate,div_eq_mul_inv] using he
  have ha := hg.continuous_bound_le hn hc s
  have hb := hg.continuous_bound_le hn hc t
  rw [abs_sub_comm] at ha
  have hh : |f (below n s)-f (below n t)| ≤ 4*√(log n)*√(δ+2/n) :=
    (hg n le_rfl (bin n s) (bin n t)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₃) (by positivity))
  linarith [abs_sub_le (f s) (f (below n s)) (f t),
    abs_sub_le (f (below n s)) (f (below n t)) (f t)]

end NonparametricBayes.KieferCoupling
