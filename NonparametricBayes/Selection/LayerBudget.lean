/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalEntropyTest

/-! # Geometric budgets for testing and prior-mass ratios
GV (2017), Theorem 8.11, pp. 200–202. The constants below reserve half
the quadratic testing exponent for prior growth, then split the rest
between the denominator and a summable error.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

/-- The quantity `exp (-t)`, as an extended nonnegative number. -/
def layerDecay (t : ℝ) := ENNReal.ofReal (Real.exp (-t))

theorem layerDecay_pow (t : ℝ) (k : ℕ) :
    layerDecay t ^ k = ENNReal.ofReal (Real.exp (-t * k)) := by
  rw [layerDecay, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm]

theorem layer_size_le {N k : ℕ} {t : ℝ} (ht : 0 < t) (hN : (N : ℝ) ≤ Real.exp t) :
    (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)) ≤ layerDecay t ^ (k+1) := by
  rw [layerDecay_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg ht.le (sq_nonneg (k:ℝ))]

/-- A local prior ratio may grow exponentially at half the testing exponent. -/
theorem layer_miss_le {t : ℝ} {k : ℕ} {w m : ℝ≥0∞} (ht : 0 < t) (hw : w ≠ ∞)
    (hm : m ≤ w * ENNReal.ofReal (Real.exp (3*t*((k:ℝ)+1)^2))) :
    ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)) * m ≤
      (ENNReal.ofReal (Real.exp (-(t+t))) * ENNReal.ofReal (w.toReal/2)) *
        (2 * layerDecay t ^ (k+1)) := by
  apply (mul_le_mul' le_rfl hm).trans
  have hh : ENNReal.ofReal (w.toReal/2) * 2 = w := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ two_ne_zero,
      ENNReal.ofReal_toReal hw]
  rw [layerDecay_pow]
  conv_rhs => rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (w.toReal/2)), hh, mul_left_comm]
  conv_lhs => rw [mul_left_comm]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  push_cast
  nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg ht.le (sq_nonneg (k:ℝ))]

/-- Sum of geometric budgets. -/
def layerSeries (t : ℝ) := layerDecay t * (1 - layerDecay t)⁻¹

theorem layerSeries_tendsto {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) : Tendsto (fun i => layerSeries (t i)) l (𝓝 0) := by
  have h : Tendsto (fun i => layerDecay (t i)) l (𝓝 0) := by
    simpa [layerDecay,Function.comp_def] using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  have hs : Tendsto (fun i => 1 - layerDecay (t i)) l (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h (by simp)
  have hu := ENNReal.Tendsto.mul h (Or.inr (by simp : (1 : ℝ≥0∞)⁻¹ ≠ ∞))
    hs.inv (Or.inr ENNReal.zero_ne_top)
  simpa [layerSeries] using hu

end NonparametricBayes
