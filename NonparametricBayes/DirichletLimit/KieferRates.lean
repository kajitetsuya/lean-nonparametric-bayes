/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeRates

/-! # Both conditional cdf inequalities from a common simulator
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Constants are independent of the data, base, and sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure ℝ} [IsFiniteMeasure α] {K : UnitTime × ℝ≥0 → Ω → ℝ}
    {F : Generator Ω} {n : ℕ} {x : ℝ}

omit [IsProbabilityMeasure P] in
theorem Approximates.first_tail_le (h : Approximates α P K F) (hn : 2 ≤ n) (hx : 0 < x) :
    P {ω | ∃ z : Fin n → ℝ,
      ((baseCost+logCost)*(log n+α.real univ)+x)/√n ≤ deviation K F z ω} ≤
      ENNReal.ofReal (2*exp (-singleRate*x)) := by
  rw [neg_mul]
  exact h.tail_le hn (mul_pos (by unfold singleRate;norm_num) hx)
    (single_threshold_lt hn measureReal_nonneg hx)

theorem Approximates.second_tail_le (h : Approximates α P K F) (hn : 2 ≤ n) (hx : 0 < x) :
    P {ω | ∃ z : Fin n → ℝ,
      (baseCost*α.real univ+x*log n)/√n +
        2*logCost*√(log n)*x^((3:ℝ)/4)/(n:ℝ)^((1:ℝ)/4) ≤ deviation K F z ω} ≤
      ENNReal.ofReal (2*exp jointRate*exp (-jointRate*x)) := by
  rw [neg_mul]
  rcases le_total 1 x with hx'|hx'
  · refine (h.tail_le hn (mul_pos jointRate_pos hx) (joint_threshold_lt hn _ hx')).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_exp jointRate_pos.le)) (exp_pos _).le)
  refine prob_le_one.trans ?_
  rw [mul_assoc,← exp_add,ENNReal.one_le_ofReal]
  have he := one_le_exp (show 0 ≤ jointRate + -(jointRate*x) by
    nlinarith [jointRate_pos])
  linarith

/-- The simulator is defined on an auxiliary probability space. The same
space and row maps work for every choice of sampling law. -/
def CouplingLaw (α : Measure ℝ) [IsFiniteMeasure α] (P : Measure Ω)
    (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) : Prop :=
  ContinuousKiefer P K ∧
  (∀ n : ℕ, 0 < n → BrownianBridge P (bridge K n)) ∧
  ∀ n, 0 < n →
    Measurable (Function.uncurry (F n)) ∧
    (∀ z : Fin n → ℝ, ∃ Q : Measure Draw, ∃ _ : IsProbabilityMeasure Q,
      IsDirichletProcess (α + ∑ j, Measure.dirac (z j)) Q ∧ MeasurePreserving (F n z) P Q) ∧
    (2 ≤ n → ∀ x : ℝ, 0 < x →
      P {ω | ∃ z : Fin n → ℝ,
        ((baseCost+logCost)*(log n+α.real univ)+x)/√n ≤ deviation K F z ω} ≤
        ENNReal.ofReal (2*exp (-singleRate*x)) ∧
      P {ω | ∃ z : Fin n → ℝ,
        (baseCost*α.real univ+x*log n)/√n +
          2*logCost*√(log n)*x^((3:ℝ)/4)/(n:ℝ)^((1:ℝ)/4) ≤ deviation K F z ω} ≤
        ENNReal.ofReal (2*exp jointRate*exp (-jointRate*x)))

theorem Approximates.coupling_law (h : Approximates α P K F) : CouplingLaw α P K F :=
  ⟨h.1,fun _ hn => h.1.brownianBridge_bridge hn,fun _ hn =>
    ⟨(h.2 _ hn).1,h.posterior hn,fun hn₂ _ hx => ⟨h.first_tail_le hn₂ hx,h.second_tail_le hn₂ hx⟩⟩⟩

end NonparametricBayes.KieferCoupling
