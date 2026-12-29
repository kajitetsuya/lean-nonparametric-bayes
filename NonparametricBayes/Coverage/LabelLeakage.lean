/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BandEvidence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Leakage after searching a finite collection of models
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A2(i), PDF pp. 8–9 and Appendix B.3, p. 68. The empirical maximum requires a sum of label costs. An almost sure bound on the selected evidence is not needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open Finset

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P]
    {ρ : ℕ → Measure X} [∀ j, IsProbabilityMeasure (ρ j)]
    {w : ℕ → Y → X → ℝ≥0∞} {A : ℕ → Set X}

def portion (ρ : Measure X) (w : Y → X → ℝ≥0∞) (A : Set X) (y : Y) :=
  ∫⁻ x in A, w y x ∂ρ

theorem lintegral_portion_le_measure {j : ℕ} (hm : Measurable (Function.uncurry (w j)))
    (he : ∀ x ∈ A j, (∫⁻ y, w j y x ∂P) ≤ 1) (ha : MeasurableSet (A j)) :
    (∫⁻ y, portion (ρ j) (w j) (A j) y ∂P) ≤ ρ j (A j) := by
  unfold portion
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact (setLIntegral_mono' ha he).trans_eq (by rw [setLIntegral_const,one_mul])

theorem search_cost_le {S : Finset ℕ} {b : ℝ≥0∞}
    (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hm : ∀ j ∈ S, Measurable (Function.uncurry (w j)))
    (he : ∀ j ∈ S, ∀ x ∈ A j, (∫⁻ y, w j y x ∂P) ≤ 1)
    (ha : ∀ j ∈ S, MeasurableSet (A j)) :
    P {y | ∃ j ∈ S, b ≤ portion (ρ j) (w j) (A j) y} ≤
      (∑ j ∈ S, ρ j (A j))/b := by
  let B := fun j => {y | b ≤ portion (ρ j) (w j) (A j) y}
  have h (j) (hj : j ∈ S) : P (B j) ≤ ρ j (A j)/b := by
    have hu : Measurable (portion (ρ j) (w j) (A j)) := (hm j hj).lintegral_prod_right
    refine (meas_ge_le_lintegral_div (μ := P) hu.aemeasurable hb.1.ne' hb.2.ne).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' (lintegral_portion_le_measure (hm j hj) (he j hj) (ha j hj)) le_rfl
  have hs : {y | ∃ j ∈ S, b ≤ portion (ρ j) (w j) (A j) y} = ⋃ j ∈ S, B j := by
    ext y;simp [B]
  rw [hs,div_eq_mul_inv,Finset.sum_mul]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj =>
    (h j hj).trans_eq (div_eq_mul_inv _ _))

end NonparametricBayes.SieveCoverage
