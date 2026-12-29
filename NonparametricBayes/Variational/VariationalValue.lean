/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Product
public import NonparametricBayes.Fractional.RelativePosterior

/-! # Variational objective for an arbitrary class of laws
GV (2017), §5.3, (5.8), pp. 109–110. Use the unnormalized
joint measure at the observed data. The objective is minus infinity
for singular proposals or infinite log cost.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes
open Hellinger

variable {Θ : Type*} [MeasurableSpace Θ]

def variationalValue (Q U : Measure Θ) : EReal :=
  if Q ≪ U ∧ Integrable (llr Q U) Q then ↑(-(∫ θ, llr Q U θ ∂Q)) else ⊥

theorem variationalValue_smul (Q R : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) :
    variationalValue Q (z • R) =
      if klDiv Q R = ∞ then ⊥ else ↑(Real.log z.toReal - (klDiv Q R).toReal) := by
  have ha : Q ≪ z • R ↔ Q ≪ R := ⟨fun h =>
    h.trans (Measure.AbsolutelyContinuous.rfl.smul_left z), fun h => h.smul_right hz.1.ne'⟩
  by_cases h : Q ≪ R
  · have he := llr_smul_right h z hz.1.ne' hz.2.ne
    have hi : Integrable (llr Q (z • R)) Q ↔ Integrable (llr Q R) Q := by
      rw [integrable_congr he]
      constructor
      · intro h'
        have hh := h'.add (integrable_const (Real.log z.toReal))
        change Integrable (fun x => llr Q R x - Real.log z.toReal + Real.log z.toReal) Q at hh
        simpa only [sub_add_cancel] using hh
      · exact fun h' => h'.sub (integrable_const _)
    by_cases ht : Integrable (llr Q R) Q
    · have hn := klDiv_ne_top_iff.mpr ⟨h,ht⟩
      rw [variationalValue,ite_eq_left (And.intro (ha.mpr h) (hi.mpr ht)),ite_eq_right hn,
        integral_congr_ae he,integral_sub ht (integrable_const _),integral_const,
        probReal_univ,one_smul, toReal_klDiv_of_measure_eq h (by simp), neg_sub]
    have hn : klDiv Q R = ∞ := by
      by_contra he'
      exact ht (klDiv_ne_top_iff.mp he').2
    rw [ite_eq_left hn]
    simp [variationalValue,hi,ht]
  rw [ite_eq_left (klDiv_of_not_ac h)]
  simp [variationalValue,ha,h]

theorem variationalValue_le (Q R : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) :
    variationalValue Q (z • R) ≤ ↑(Real.log z.toReal) := by
  rw [variationalValue_smul Q R hz]
  split_ifs
  · exact bot_le
  exact EReal.coe_le_coe_iff.mpr (sub_le_self _ ENNReal.toReal_nonneg)

theorem variationalValue_le_variationalValue_iff_klDiv_le_klDiv (Q T R : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure T] [IsProbabilityMeasure R]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) :
    variationalValue Q (z • R) ≤ variationalValue T (z • R) ↔
      klDiv T R ≤ klDiv Q R := by
  rw [variationalValue_smul Q R hz,variationalValue_smul T R hz]
  by_cases hq : klDiv Q R = ∞
  · simp [hq]
  by_cases ht : klDiv T R = ∞
  · rw [ite_eq_right hq,ite_eq_left ht,ht]
    exact iff_of_false (not_le.mpr (EReal.bot_lt_coe _)) (not_le.mpr (lt_top_iff_ne_top.mpr hq))
  rw [ite_eq_right hq,ite_eq_right ht,EReal.coe_le_coe_iff,
    sub_le_sub_iff_left, ENNReal.toReal_le_toReal ht hq]

theorem variationalValue_eq_log_toReal_iff (Q R : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) :
    variationalValue Q (z • R) = ↑(Real.log z.toReal) ↔ Q = R := by
  have he : variationalValue R (z • R) = ↑(Real.log z.toReal) := by
    simp [variationalValue_smul R R hz,klDiv_self]
  constructor
  · intro h
    have hh :=
        (variationalValue_le_variationalValue_iff_klDiv_le_klDiv R Q R hz).mp (he.trans h.symm).le
    rw [klDiv_self] at hh
    exact klDiv_eq_zero_iff.mp (le_antisymm hh bot_le)
  · rintro rfl
    exact he

/-- Equivalence over an arbitrary, possibly nonconvex class. -/
theorem variationalValue_optimal (Q R : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞)
    (S : Set (Measure Θ)) (hS : ∀ T ∈ S, IsProbabilityMeasure T) :
    (∀ T ∈ S, variationalValue T (z • R) ≤ variationalValue Q (z • R)) ↔
    (∀ T ∈ S, klDiv Q R ≤ klDiv T R) := by
  refine forall_congr' fun T => forall_congr' fun ht => ?_
  let _ := hS T ht
  exact variationalValue_le_variationalValue_iff_klDiv_le_klDiv T Q R hz

end NonparametricBayes
