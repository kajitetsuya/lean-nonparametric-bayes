/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ExceptionalEvidence
public import NonparametricBayes.Coverage.EvidenceChoice

/-! # A small exceptional component can select its own model
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. A deterministic lower bound for the matching label beats every other evidence. The selected posterior then concentrates on the exceptional component, for every maximizing choice.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {Y X : Type*} [MeasurableSpace X]
    {ρ : ℕ → Measure X} [∀ j, IsProbabilityMeasure (ρ j)]
    {w : ℕ → Y → X → ℝ≥0∞} {y : Y} {j k : ℕ}
    {S : Finset ℕ} {E : Set X}

omit [∀ j, IsProbabilityMeasure (ρ j)] in
theorem winning_label_eq (hj : j ∈ S) (h : best ρ w S y k)
    (hg : 1 < portion (ρ j) (w j) E y)
    (ho : ∀ i ∈ S, i ≠ j → evidence (ρ i) (w i) y ≤ 1) :
    k = j := by
  by_contra hn
  exact hg.not_ge ((setLIntegral_le_lintegral E (w j y)).trans
    ((h.2 j hj).trans (ho k h.1 hn)))

omit [∀ j, IsProbabilityMeasure (ρ j)] in
theorem winner_tail {B : ℝ≥0∞}
    (hj : j ∈ S) (h : best ρ w S y k)
    (hb : 1 < B) (he : MeasurableSet E) (hg : B ≤ portion (ρ j) (w j) E y)
    (hf : portion (ρ j) (w j) E y < ∞) (hr : portion (ρ j) (w j) Eᶜ y ≤ 1)
    (ho : ∀ i ∈ S, i ≠ j → evidence (ρ i) (w i) y ≤ 1) :
    k = j ∧ weightedUpdate (ρ k) (w k y) (ρ k) Eᶜ ≤ 1/B := by
  have ht := winning_label_eq hj h (hb.trans_le hg) ho
  subst k
  refine ⟨rfl,?_⟩
  have hm := measure_weightedUpdate_compl_le (w := w j y) (ρ := ρ j) (F := ρ j)
    he ⟨zero_lt_one.trans (hb.trans_le hg),hf⟩ (hr.trans_lt ENNReal.one_lt_top)
  exact hm.trans ((ENNReal.div_le_div_right hr _).trans (ENNReal.div_le_div_left hg 1))

omit [∀ j, IsProbabilityMeasure (ρ j)] in
theorem portion_eq_measure {B : ℝ≥0∞} (he : MeasurableSet E)
    (hg : ∀ x ∈ E, w j y x = B) : portion (ρ j) (w j) E y = B * ρ j E := by
  rw [portion,← setLIntegral_const]
  exact lintegral_congr_ae ((ae_restrict_mem he).mono fun x hx => hg x hx)

theorem portion_le_one (he : MeasurableSet E) (hg : ∀ x ∈ E, w j y x ≤ 1) :
    portion (ρ j) (w j) E y ≤ 1 :=
  (setLIntegral_mono' he hg).trans (by rw [setLIntegral_const,one_mul];exact prob_le_one)

end NonparametricBayes.SieveCoverage
