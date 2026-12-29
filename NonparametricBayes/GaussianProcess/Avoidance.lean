/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SampleTransfer

/-! # Avoidance events for disjoint cells
Rosa, arXiv:2512.20503v1, Theorem 3, p. 13. Distinct empty cells in a fixed-size iid
sample have nonpositive covariance. This fact does not require
an equiprobable design or a finite design space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
attribute [local instance] isProbabilityMeasure_sample

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {A B : Set X} {n : ℕ}

def avoid (n : ℕ) (A : Set X) := Set.pi (univ : Set (Fin n)) fun _ => Aᶜ

theorem measurableSet_avoid (ha : MeasurableSet A) :
    MeasurableSet (avoid n A) := MeasurableSet.univ_pi (fun _ => ha.compl)

theorem measureReal_sample_eq (P : Measure X) [IsProbabilityMeasure P] (ha : MeasurableSet A)
    (n : ℕ) : (sample P n).real (avoid n A) = (1-P.real A)^n := by
  rw [measureReal_def,sample,avoid,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_pow,← measureReal_def,probReal_compl_eq_one_sub ha]

omit [MeasurableSpace X] in
theorem avoid_union (n : ℕ) (A B : Set X) :
    avoid n A ∩ avoid n B = avoid n (A ∪ B) := by
  ext x
  simp [avoid,Set.mem_pi,forall_and]

theorem measureReal_sample_le (P : Measure X) [IsProbabilityMeasure P]
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) (n : ℕ) :
    (sample P n).real (avoid n A ∩ avoid n B) ≤
      (sample P n).real (avoid n A) * (sample P n).real (avoid n B) := by
  rw [avoid_union,measureReal_sample_eq P (ha.union hb),measureReal_sample_eq P ha,
      measureReal_sample_eq P hb,← mul_pow]
  refine pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) ?_ _
  rw [measureReal_union hd hb]
  linarith [mul_nonneg (measureReal_nonneg (μ := P) (s := A))
    (measureReal_nonneg (μ := P) (s := B))]

end NonparametricBayes.UnseenBasis
