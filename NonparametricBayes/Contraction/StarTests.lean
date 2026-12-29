/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.StarExperiment
public import NonparametricBayes.Testing.Cover

/-! # Uniform local tests for the two-metric experiment
GV (2017), (8.17), pp. 206–207. Each admissible testing ball
uses at most two atoms under the truth, with no type-II error.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.TwoMetricCounterexample

variable {X : Type*}

theorem close_to_spike {x z : Bool ⊕ X} {r : ℝ} (hr : 0 < r)
    (hx : r < distance x) (hz : coverMetric z x < r/2) :
    z ≠ origin ∧ (z = x ∨ z = hub) := by
  have he : distance x ≤ 1 := by unfold distance lossMetric; split_ifs <;> norm_num
  have hn : x ≠ origin := by intro h; rw [h,distance_eq_zero] at hx; linarith
  by_cases heq : z = x
  · exact ⟨heq ▸ hn,Or.inl heq⟩
  rw [coverMetric,ite_eq_right heq] at hz
  split_ifs at hz with h
  · rcases h.1 with h₁|h₁
    · exact ⟨h.2.1,Or.inr h₁⟩
    rw [h₁,distance_eq] at hx
    linarith
  linarith

def representative (x₀ : X) : Bool ⊕ X → X := Sum.elim (fun _ => x₀) id

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]

theorem laws_eq_dirac_representative (P : Measure X) (x₀ : X) {z : Bool ⊕ X} (hz : z ≠ origin) :
    laws P x₀ z = Measure.dirac (representative x₀ z) := by
  rcases z with b|x
  · cases b
    · rfl
    exact (hz rfl).elim
  rfl

theorem testable_laws (P : Measure X) (x₀ : X) {n : ℕ}
    (hsmall : ∀ x y : X, P {x} + P {y} ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))))
    (r : ℝ) (hr : 0 < r) (x : Bool ⊕ X) (hx : r < distance x) :
    Testable P (laws P x₀) {z | coverMetric z x < r/2}
      (ENNReal.ofReal (Real.exp (-(n*r^2)))) (ENNReal.ofReal (Real.exp (-(n*r^2)))) := by
  let B := ({representative x₀ x} : Set X) ∪ {x₀}
  have hB : MeasurableSet B := (measurableSet_singleton _).union (measurableSet_singleton _)
  refine ⟨B.indicator 1,measurable_const.indicator hB,?_,?_,?_⟩
  · intro y; by_cases hy : y ∈ B <;> simp [hy]
  · rw [lintegral_indicator_one hB]
    have he : distance x ≤ 1 := by unfold distance lossMetric; split_ifs <;> norm_num
    refine (measure_union_le _ _).trans ((hsmall _ _).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
    have h1 : r^2 ≤ 1 := by nlinarith
    exact neg_le_neg (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  intro z hz
  obtain ⟨h0,h1⟩ := close_to_spike hr hx hz
  have hm : representative x₀ z ∈ B := by
    rcases h1 with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  rw [laws_eq_dirac_representative P x₀ h0,lintegral_dirac,indicator_of_mem hm,Pi.one_apply,
      tsub_self]
  exact zero_le

theorem measure_uniformOn_le [Nonempty X] {n : ℕ}
    (hn : 2 * Real.exp (n:ℝ) ≤ Fintype.card X) (x y : X) :
    uniformOn univ {x} + uniformOn univ {y} ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
  rw [uniformOn_univ,uniformOn_univ,Measure.count_singleton,Measure.count_singleton]
  have h : (0:ℝ) < Fintype.card X := by positivity
  have he : 1/(Fintype.card X:ℝ) + 1/(Fintype.card X:ℝ) ≤ Real.exp (-(n:ℝ)) := by
    rw [← add_div,Real.exp_neg,← one_div,div_le_div_iff₀ h (Real.exp_pos _)]
    linarith
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_div_of_pos h,
    ENNReal.ofReal_one,ENNReal.ofReal_natCast] at hh
  exact hh

end NonparametricBayes.TwoMetricCounterexample
