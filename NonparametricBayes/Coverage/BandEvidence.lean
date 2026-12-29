/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWeightEvidence

/-! # Simultaneous evidence denominators on a model band
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A4(i), PDF p. 9 and Section 5, pp. 28–30. Every retained denominator must be controlled on the same event. Each witness lives inside its own sieve.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → Y → X → ℝ≥0∞}
    {W : ℕ → Set X} {c v D : ℝ}

def evidence (ρ : Measure X) (w : Y → X → ℝ≥0∞) (y : Y) := ∫⁻ x, w y x ∂ρ

def weakLabel (ρ : ℕ → Measure X) (w : ℕ → Y → X → ℝ≥0∞)
    (W : ℕ → Set X) (c D : ℝ) (i : ℕ) :=
  {y | evidence (ρ i) (w i) y ≤ ENNReal.ofReal (exp (-(c+D)*i))*ρ i (W i)}

theorem measure_weakLabel_le {i : ℕ} (hi : 0 < i) (hD : 0 < D)
    (hw : Measurable (Function.uncurry (w i))) (hW : MeasurableSet (W i))
    (hp : ρ i (W i) ≠ 0)
    (h : ∀ x ∈ W i, LogWeightBudget P (fun y => w i y x) (c*i) (ENNReal.ofReal (v*i))) :
    P (weakLabel ρ w W c D i) ≤ ENNReal.ofReal (v/(D^2*i)) := by
  have ht := log_weight_evidence_le («π» := ρ i) hw hW hp
    (show 0 < D*i by positivity) h
  rw [show -(c*i+D*i) = -(c+D)*(i:ℝ) by ring,← ENNReal.ofReal_div_of_pos
    (by positivity),show v*i/(D*i)^2 = v/(D^2*i) by field_simp] at ht
  exact ht

theorem measure_iUnion_weakLabel_le (S : Finset ℕ) {m : ℝ} (hm : 0 < m) (hv : 0 ≤ v) (hD : 0 < D)
    (hl : ∀ i ∈ S, m ≤ (i:ℝ))
    (hw : ∀ i ∈ S, Measurable (Function.uncurry (w i))) (hW : ∀ i ∈ S, MeasurableSet (W i))
    (hp : ∀ i ∈ S, ρ i (W i) ≠ 0)
    (h : ∀ i ∈ S, ∀ x ∈ W i, LogWeightBudget P (fun y => w i y x) (c*i)
      (ENNReal.ofReal (v*i))) :
    P (⋃ i ∈ S, weakLabel ρ w W c D i) ≤ ENNReal.ofReal (S.card * (v/(D^2*m))) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh : 0 < i := by exact_mod_cast hm.trans_le (hl i hi)
  exact (measure_weakLabel_le hh hD (hw i hi) (hW i hi) (hp i hi) (h i hi)).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hv (by positivity)
      (mul_le_mul_of_nonneg_left (hl i hi) (sq_nonneg _))))

end NonparametricBayes.SieveCoverage
