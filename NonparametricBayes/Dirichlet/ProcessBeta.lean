/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletBeta
public import NonparametricBayes.Dirichlet.DirichletMoments

/-! # The distribution of a Dirichlet process evaluation
GV (2017), Definition 4.1 and Proposition 4.2, pp. 59–60. Ordinary beta
measures apply in the interior. The two endpoints are deterministic.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {s : Set X}

theorem IsDirichletProcess.ae_eval_zero_eq_zero (h : IsDirichletProcess α D)
    (hs : MeasurableSet s) (hz : α s = 0) : ∀ᵐ p ∂D, (↑(p : ProbabilityMeasure X) : Measure X) s = 0 := by
  have hm : Measurable (fun p : ProbabilityMeasure X => (p : Measure X) s) :=
    (Measure.measurable_coe hs).comp measurable_subtypeVal
  exact (lintegral_eq_zero_iff hm).mp (by rw [h.mean_eq hs, hz, ENNReal.zero_div])

theorem IsDirichletProcess.ae_eval_one_eq_one (h : IsDirichletProcess α D)
    (hs : MeasurableSet s) (hz : α sᶜ = 0) : ∀ᵐ p ∂D, (↑(p : ProbabilityMeasure X) : Measure X) s = 1 := by
  filter_upwards [h.ae_eval_zero_eq_zero hs.compl hz] with p hp
  have he := measure_add_measure_compl (μ := (p : Measure X)) hs
  rwa [hp, add_zero, measure_univ] at he

/-- A measurable event with positive base mass on both sides has an
ordinary beta distributed random probability. -/
theorem IsDirichletProcess.map_measureReal_eq_betaMeasure_measureReal (h : IsDirichletProcess α D)
    (hs : MeasurableSet s) (ha : α s ≠ 0) (hb : α sᶜ ≠ 0) :
    D.map (fun p : ProbabilityMeasure X => (p : Measure X).real s) = betaMeasure (α.real s) (α.real sᶜ) := by
  classical
  let f := fun x => if x ∈ s then true else false
  have hf : Measurable f := Measurable.ite hs measurable_const measurable_const
  have he : f ⁻¹' {true} = s := by ext; simp [f]
  have he' : f ⁻¹' {false} = sᶜ := by ext; simp [f]
  let a := partitionShape f α
  have hp : 0 < a true := by
    unfold a partitionShape
    rw [he]
    exact ENNReal.toNNReal_pos ha (measure_ne_top _ _)
  have hq : 0 < a false := by
    unfold a partitionShape
    rw [he']
    exact ENNReal.toNNReal_pos hb (measure_ne_top _ _)
  have ht : ∑ i, a i = a true + a false := by simp
  have hh := map_dirichletLaw_eq_betaMeasure a true hp hq ht
  have hu : D.map (partitionVector f) = dirichletLaw a := h.2 Bool f hf
  rw [← hu, Measure.map_map (measurable_pi_apply true) (measurable_partitionVector hf)] at hh
  simp only [Function.comp_def, partitionVector, a, partitionShape, he, he'] at hh
  exact hh

end NonparametricBayes
