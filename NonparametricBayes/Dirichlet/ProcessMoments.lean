/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletMoments

/-! # Joint moments of overlapping events
GV (2017), Proposition 4.2, p. 60. A four-cell refinement handles
overlapping sets, including repeated, nested, and null events.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- The second-moment identity on any two cells, including the diagonal. -/
theorem IsDirichletProcess.cross_cell_eq (h : IsDirichletProcess α D)
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]
    {f : X → I} (hf : Measurable f) (i j : I) :
    (∫⁻ p, (p : Measure X) (f ⁻¹' {i}) * (p : Measure X) (f ⁻¹' {j}) ∂D) *
        α univ * (α univ + 1) =
      (α (f ⁻¹' {i}) + if i = j then 1 else 0) * α (f ⁻¹' {j}) := by
  have hm := lintegral_dirichletLaw_eq_update (partitionShape f α) i j
  rw [partitionShape_total_eq hf, ← h.2 I f hf,
    lintegral_map (show Measurable
      (fun p : I → ℝ => ENNReal.ofReal (p i) * ENNReal.ofReal (p j)) by fun_prop)
      (measurable_partitionVector hf)] at hm
  by_cases hij : i = j
  · subst i
    simpa [partitionVector, partitionShape, measure_ne_top] using hm
  simpa [hij, Function.update_of_ne hij, partitionVector, partitionShape, measure_ne_top] using hm

/-- Joint second moment in a form that avoids dividing by a cell mass. -/
theorem IsDirichletProcess.cross_mul_eq (h : IsDirichletProcess α D)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫⁻ p, (p : Measure X) s * (p : Measure X) t ∂D) * α univ * (α univ + 1) =
      α s * α t + α (s ∩ t) := by
  classical
  let f := fun x => (if x ∈ s then true else false, if x ∈ t then true else false)
  have hf : Measurable f := (Measurable.ite hs measurable_const measurable_const).prodMk
    (Measurable.ite ht measurable_const measurable_const)
  let a := (true,false)
  let b := (false,true)
  let c := (true,true)
  let u := fun j => f ⁻¹' {j}
  have hu (j) : MeasurableSet (u j) := hf (measurableSet_singleton _)
  have hst : s ∩ t = u c := by ext x; simp [u, c, f, Prod.mk.injEq]
  have es (μ : Measure X) : μ s = μ (u a) + μ (u c) := by
    have hh : s = u a ∪ u c := by
      ext x
      by_cases hx : x ∈ t <;> simp [u, a, c, f, hx, Prod.mk.injEq]
    rw [hh, measure_union _ (hu c)]
    exact Disjoint.preimage _ (disjoint_singleton.mpr (by decide : a ≠ c))
  have et (μ : Measure X) : μ t = μ (u b) + μ (u c) := by
    have hh : t = u b ∪ u c := by
      ext x
      by_cases hx : x ∈ s <;> simp [u, b, c, f, hx, Prod.mk.injEq]
    rw [hh, measure_union _ (hu c)]
    exact Disjoint.preimage _ (disjoint_singleton.mpr (by decide : b ≠ c))
  have hm (i) : Measurable (fun p : ProbabilityMeasure X => (p : Measure X) (u i)) :=
    (Measure.measurable_coe (hu i)).comp measurable_subtypeVal
  rw [hst]
  have ex (μ : Measure X) : μ s * μ t =
      (μ (u a) * μ (u b) + μ (u a) * μ (u c)) +
      (μ (u c) * μ (u b) + μ (u c) * μ (u c)) := by
    rw [es, et, add_mul, mul_add, mul_add]
  simp only [ex]
  rw [lintegral_add_left (show Measurable (fun p : ProbabilityMeasure X =>
      (p : Measure X) (u a) * (p : Measure X) (u b) +
      (p : Measure X) (u a) * (p : Measure X) (u c)) from
      ((hm a).mul (hm b)).add ((hm a).mul (hm c))),
    lintegral_add_left (show Measurable (fun p : ProbabilityMeasure X =>
      (p : Measure X) (u a) * (p : Measure X) (u b)) from (hm a).mul (hm b)),
    lintegral_add_left (show Measurable (fun p : ProbabilityMeasure X =>
      (p : Measure X) (u c) * (p : Measure X) (u b)) from (hm c).mul (hm b))]
  have he (i j) : (∫⁻ p, (p : Measure X) (u i) * (p : Measure X) (u j) ∂D) *
      α univ * (α univ + 1) = (α (u i) + if i = j then 1 else 0) * α (u j) :=
    h.cross_cell_eq hf i j
  simp only [add_mul, he, ite_eq_right (by decide : a ≠ b), ite_eq_right (by decide : a ≠ c),
    ite_eq_right (by decide : c ≠ b), ite_true, add_zero, one_mul]
  ring

end NonparametricBayes
