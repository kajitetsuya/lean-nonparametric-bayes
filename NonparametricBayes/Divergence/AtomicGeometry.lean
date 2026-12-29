/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HellingerTests

/-! # Atomic models. GV (2017), Lemma B.1, pp. 517–518 and Kaji (2026), Theorem 2. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a positive atom the density is the ratio of masses, even if the first
law has a singular part away from the atom (used here in the dominated case). -/
theorem rnDeriv_at_atom_eq {P Q : Measure X} [IsFiniteMeasure P] [SigmaFinite Q]
    (h : P ≪ Q) {x : X} (hp : Q {x} ≠ 0) (ht : Q {x} ≠ ∞) :
    P.rnDeriv Q x = P {x} / Q {x} := by
  have he := Measure.setLIntegral_rnDeriv' h (measurableSet_singleton x)
  rw [Measure.restrict_singleton, lintegral_smul_measure, smul_eq_mul, lintegral_dirac] at he
  rw [← he, mul_comm, ENNReal.mul_div_cancel_right hp ht]

omit [MeasurableSingletonClass X] in
/-- Counting measure dominates any measure on a discrete space. -/
theorem absolutelyContinuous_count (P : Measure X) : P ≪ Measure.count := by
  intro s hs
  rw [Measure.count_eq_zero_iff.mp hs, measure_empty]

/-- Hellinger geometry without a strict positivity restriction on cell probabilities. -/
theorem hellingerSq_finite [Fintype X] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hellingerSq P Q = ∑ x : X, ENNReal.ofReal
      ((Real.sqrt (P {x}).toReal - Real.sqrt (Q {x}).toReal)^2) := by
  rw [hellingerSq_reference (absolutelyContinuous_count P) (absolutelyContinuous_count Q),
      lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rnDeriv_at_atom_eq (absolutelyContinuous_count P) (by simp) (by simp),
    rnDeriv_at_atom_eq (absolutelyContinuous_count Q) (by simp) (by simp), Measure.count_singleton,
    div_one, div_one, mul_one]

/-- A lower mass bound for each candidate cell implies that a fixed cutoff
removes the entire positive likelihood tail. -/
theorem tailLogMoment_eq_zero_of_atoms (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a : ℝ} (ha : 0 < a)
    (hm : ∀ x, a ≤ (Q {x}).toReal) (k : ℝ) :
    tailLogMoment P Q a⁻¹ k = 0 := by
  have hn (x : X) : Q {x} ≠ 0 := fun h => by
    have ht := hm x
    rw [h, ENNReal.toReal_zero] at ht
    exact ha.not_ge ht
  have hac : P ≪ Q := by
    intro s hs
    have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hn x (measure_mono_null (singleton_subset_iff.mpr hx) hs)
    rw [he, measure_empty]
  have he : tailEvent P Q a⁻¹ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change Real.log a⁻¹ < Real.log (P.rnDeriv Q x).toReal at hx
    rw [rnDeriv_at_atom_eq hac (hn x) (measure_ne_top _ _), ENNReal.toReal_div] at hx
    have hle : (P {x}).toReal / (Q {x}).toReal ≤ a⁻¹ := by
      rw [← one_div]
      have hu : (P {x}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := {x}))
      exact div_le_div₀ zero_le_one hu ha (hm x)
    by_cases hp : P {x} = 0
    · have hqa := (hm x).trans (show (Q {x}).toReal ≤ 1 by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := {x})))
      simp only [hp, ENNReal.toReal_zero, zero_div, Real.log_zero, Real.log_inv] at hx
      linarith [Real.log_nonpos ha.le hqa]
    exact hx.not_ge (Real.log_le_log (div_pos
      (ENNReal.toReal_pos hp (measure_ne_top P _)) (ha.trans_le (hm x))) hle)
  rw [tailLogMoment_of_ac hac, he]
  simp

end NonparametricBayes
