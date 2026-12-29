/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.LayerBudget

/-! # Exponent accounting for adaptive rates
GV (2017), Theorem 10.3, pp. 273–276. The inner radii are
spaced by one third of the starting radius. Thus the squared
outer radius is less than twice the squared inner radius,
also on the very first layer.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes

def stepFactor (j : ℕ) := 1 + (j:ℝ)/3

theorem one_le_stepFactor (j : ℕ) : 1 ≤ stepFactor j :=
  le_add_of_nonneg_right (by positivity)

theorem stepFactor_sq_le (j : ℕ) :
    (j+1:ℝ) ≤ 2*(stepFactor j)^2 ∧ (stepFactor (j+1))^2 ≤ 2*(stepFactor j)^2 := by
  unfold stepFactor
  push_cast
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem add_one_le_sq_stepFactor {a b c r : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (h : b+c+2*r ≤ a) (j : ℕ) :
    b+c+r*(j+1:ℝ) ≤ a*(stepFactor j)^2 := by
  have ht : 1 ≤ (stepFactor j)^2 := one_le_pow₀ (one_le_stepFactor j)
  have hv := mul_le_mul_of_nonneg_right h (sq_nonneg (stepFactor j))
  linarith [mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_left ht hc,
    mul_le_mul_of_nonneg_left (stepFactor_sq_le j).1 hr]

def normalizedCost (t m : ℝ) := ENNReal.ofReal (m*exp (-t))

theorem tsum_normalizedCost_le_one {I : Type*} {m : I → ℝ} {t : ℝ}
    (hm : ∀ i, 0 < m i) (hs : ∑' i, ENNReal.ofReal (m i) ≤ ENNReal.ofReal (exp t)) :
    ∑' i, normalizedCost t (m i) ≤ 1 := by
  have hh (i) : normalizedCost t (m i) = ENNReal.ofReal (m i)*ENNReal.ofReal (exp (-t)) :=
    ENNReal.ofReal_mul (hm i).le
  simp_rw [hh]
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul' hs le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one]

theorem ofReal_le_normalizedCost {m t r E T : ℝ} {N : ℕ}
    (hm : 0 < m) (ht : 0 ≤ t) (hr : 0 ≤ r) (hE : 0 ≤ E)
    (he : E+t+2*r ≤ T) (hN : (N:ℝ) ≤ exp E) (j : ℕ) :
    N * ENNReal.ofReal (m*exp (-T*(stepFactor j)^2)) ≤
      normalizedCost t m * layerDecay r ^ (j+1) := by
  rw [normalizedCost,layerDecay_pow,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
  rw [mul_left_comm, mul_assoc m,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [exp_le_exp]
  push_cast
  linarith [add_one_le_sq_stepFactor hE ht hr he j]

def witnessBudget (t : ℝ) (w : ℝ≥0∞) :=
  ENNReal.ofReal (exp (-(t+t))) * ENNReal.ofReal (w.toReal/2)

theorem witnessBudget_ne_zero {w : ℝ≥0∞} (hw : 0 < w) (hf : w ≠ ∞) (t : ℝ) :
    witnessBudget t w ≠ 0 :=
  mul_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (half_pos (ENNReal.toReal_pos hw.ne' hf))).ne'

theorem ofReal_le_witnessBudget {m t r L T : ℝ} {w u : ℝ≥0∞}
    (hm : 0 < m) (ht : 0 ≤ t) (hr : 0 ≤ r) (hl : 0 ≤ L)
    (he : 3*t+2*r ≤ T-2*L) (hw : w ≠ ∞) (j : ℕ)
    (hu : u ≤ w*ENNReal.ofReal (m^2*exp (L*(stepFactor (j+1))^2))) :
    ENNReal.ofReal (m⁻¹*exp (-T*(stepFactor j)^2))*u ≤
      witnessBudget t w * 2 * (normalizedCost t m * layerDecay r ^ (j+1)) := by
  have hh : ENNReal.ofReal (w.toReal/2) * 2 = w := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ two_ne_zero,ENNReal.ofReal_toReal hw]
  apply (mul_le_mul' le_rfl hu).trans
  rw [witnessBudget,normalizedCost,layerDecay_pow,mul_assoc _ (ENNReal.ofReal (w.toReal/2)),
    hh,mul_comm _ w,mul_assoc w,mul_left_comm _ w]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hmul (x y z : ℝ) : exp x * (m*exp y*exp z) = m * exp (x+y+z) := by
    rw [exp_add,exp_add]
    ring
  rw [mul_mul_mul_comm,show m⁻¹*m^2 = m by field_simp,← exp_add,hmul]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [exp_le_exp]
  have hh' := add_one_le_sq_stepFactor (b := 0) (c := 3*t) le_rfl (by positivity) hr
    (by simpa only [zero_add] using he) j
  push_cast
  linarith [mul_le_mul_of_nonneg_left (stepFactor_sq_le j).2 hl]

end NonparametricBayes
