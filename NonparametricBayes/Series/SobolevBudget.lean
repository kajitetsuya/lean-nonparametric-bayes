/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.InverseCost
public import NonparametricBayes.Series.HeavyEnergy

/-! # Logarithmic prices for squared error contraction
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The same logarithmic slack
pays the low frequency prediction error, the high frequency truth
energy and the restricted posterior Markov inequality.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def overhead (β ν c E : ℝ) :=
  2*((2:ℝ)^ν/c)^2 + 34*(2+(β/4)⁻¹)^4*E + 2

/-- The base rate times `(log n) ^ (p + 2)`. -/
def radius (β ν p : ℝ) (n : ℕ) := (log n)^(p+2) * baseRate β ν n

theorem sobolevCost_le_sq_rpow {β ν c L E p : ℝ} (hl : 1 ≤ L) (he : 0 ≤ E)
    (hp : 1 ≤ p) (hk : overhead β ν c E ≤ L^2) :
    sobolevCost β ν c L (headRadius p L) E + 2*L^2 ≤ (L^(p+2))^2 := by
  have h : 0 < L := by linarith
  have hh : L^4 ≤ (headRadius p L)^2 := by
    have hu : L ≤ L^p := by simpa using rpow_le_rpow_of_exponent_le hl hp
    exact le_trans (by ring_nf;exact le_rfl : L^4 ≤ (L*L)^2)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu h.le) 2)
  have h₂ : L^2 ≤ (headRadius p L)^2 := by
    have hu : L ≤ headRadius p L := le_mul_of_one_le_left h.le (one_le_rpow hl (by linarith))
    exact pow_le_pow_left₀ h.le hu 2
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 34*(2+(β/4)⁻¹)^4*E)
  have hu := mul_le_mul_of_nonneg_right hk (sq_nonneg (headRadius p L))
  unfold overhead at hu
  rw [rpow_add h,rpow_two]
  unfold sobolevCost
  unfold headRadius at *
  linarith

theorem base_budget_le {β ν c C E p : ℝ} {κ g : ℕ → ℝ} {n : ℕ}
    (hb : 0 < β) (hv : 0 ≤ ν) (hp : 1 ≤ p) (hn : 0 < n) (hl : 1 ≤ log n)
    (op : Diagonal freq κ ν c C) (hE : 0 ≤ E)
    (he : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (hk : overhead β ν c E ≤ (log n)^2) :
    (∑' i, baseCost (Finset.range (cutoff β ν n)) (fun i => noiseLevel n (freq i))
      (fun _ => headRadius p (log n)) (sensitivity κ n) g i) +
      2*ENNReal.ofReal ((log n)^2*(baseRate β ν n)^2) ≤ ENNReal.ofReal ((radius β ν p n)^2) := by
  have h : 0 < log n := by linarith
  have hr : 0 ≤ headRadius p (log n) := by unfold headRadius;positivity
  have hd : 0 ≤ sobolevCost β ν c (log n) (headRadius p (log n)) E := by
    unfold sobolevCost;positivity
  refine (add_le_add (base_cost_le hb hv hn hl op hr hE he) le_rfl).trans ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [radius,mul_pow,← mul_assoc 2,← add_mul]
  exact mul_le_mul_of_nonneg_right (sobolevCost_le_sq_rpow hl hE hp hk) (sq_nonneg _)

theorem spill_budget_le {β L r : ℝ} (hb : 0 < β) (hl : 0 < L) (hr : 0 < r)
    {w : ℝ≥0∞} (hw : w ≤ ENNReal.ofReal (r^2/(2*β))) :
    (ENNReal.ofReal (L^2*r^2))⁻¹*w ≤ ENNReal.ofReal (1/(2*β*L^2)) := by
  refine (mul_le_mul' le_rfl hw).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem low_budget_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (j:ℝ≥0∞) * ENNReal.ofReal (exp (-(2*log n))) ≤ ENNReal.ofReal (1/(n:ℝ)) := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hj) (exp_pos _).le).trans_eq ?_)
  rw [exp_neg,two_mul,exp_add,exp_log (by positivity)]
  field_simp

end NonparametricBayes.HeavyTailedSeries
