/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesWitness
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Paying for one approximating dimension and vector
GV (2017), (10.24)–(10.25), p. 291. The coefficient
small-ball input uses the sup norm at the required radius.
Its Euclidean correction is absorbed by the j log j term.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

def seriesApproxAmount (j : ℕ) (ε t : ℝ) :=
  j*(log j)^(max t 1) + j*(-log ε)

theorem log_dimension_ge {j : ℕ} (hj : 3 ≤ j) : 1 ≤ log j := by
  have hp : (3:ℝ) ≤ j := by exact_mod_cast hj
  exact (le_log_iff_exp_le (by linarith : (0:ℝ) < j)).mpr
    (by linarith [exp_one_lt_d9])

theorem seriesApproxAmount_bounds {j : ℕ} (hj : 3 ≤ j)
    {ε t : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    j*(log j)^t ≤ seriesApproxAmount j ε t ∧
    j*log j ≤ seriesApproxAmount j ε t ∧
    j*(-log ε) ≤ seriesApproxAmount j ε t := by
  have hh := log_dimension_ge hj
  have hh' := zero_le_one.trans hh
  have hp : 0 ≤ (j:ℝ)*(-log ε) := mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (log_nonpos he.le hu))
  refine ⟨(mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hh (le_max_left t 1))
    (Nat.cast_nonneg j)).trans (le_add_of_nonneg_right hp),?_,le_add_of_nonneg_left (by positivity)⟩
  have hl := rpow_le_rpow_of_exponent_le hh (le_max_right t 1)
  rw [rpow_one] at hl
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)).trans (le_add_of_nonneg_right hp)

theorem series_witness_cost_le {j : ℕ} (hj : 3 ≤ j) {x : Fin j → ℝ}
    {P : Measure (Fin j → ℝ)} {p u : ℝ≥0∞} {k t A C L ε v B : ℝ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hk : 0 ≤ k) (he : 0 < ε) (hu : ε ≤ 1)
    (hp : layerDecay (A*j*(log j)^t) ≤ p)
    (hq : layerDecay (C*j*(-log (ε/(j:ℝ)^k/√(j:ℝ)))) ≤
      P (seriesCube x (ε/(j:ℝ)^k/√(j:ℝ))))
    (hn : layerDecay v ≤ u)
    (hJ : seriesApproxAmount j ε t ≤ B*v)
    (hL : ((A+C*(k+1/2+1))*B+1)*v ≤ L) :
    layerDecay L ≤ p*(P (seriesBall x (ε/(j:ℝ)^k))*u) := by
  have hj' : 0 < j := by omega
  have hco : ENNReal.ofReal (exp (-C*j*(-log (ε/(j:ℝ)^k/√(j:ℝ))))) ≤
      P (seriesCube x (ε/(j:ℝ)^k/√(j:ℝ))) := by
    simpa only [layerDecay,neg_mul] using hq
  have hv : layerDecay (C*j*((k+1/2)*log j-log ε)) ≤ P (seriesBall x (ε/(j:ℝ)^k)) := by
    simpa only [layerDecay,neg_mul] using ofReal_exp_neg_le_measure_seriesBall hj' he hco
  refine series_mass_cost_le hp hv hn ?_
  obtain ⟨h₁,h₂,h₃⟩ := seriesApproxAmount_bounds (t := t) hj he hu
  linarith [mul_le_mul_of_nonneg_left (h₁.trans hJ) ha,
    mul_le_mul_of_nonneg_left (h₂.trans hJ) (by positivity : 0 ≤ C*(k+1/2)),
    mul_le_mul_of_nonneg_left (h₃.trans hJ) hc]

end NonparametricBayes
