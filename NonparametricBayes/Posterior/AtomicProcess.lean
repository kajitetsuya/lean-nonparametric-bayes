/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.AtomicMass

/-! # Constructing a random measure from finitely many Dirichlet weights
Finite atomic bases in GV (2017), Definition 4.1, p. 59.
The random measure lives on the original sample space.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

theorem partitionVector_eq_groupMass (x : I → X) (a : I → ℝ≥0) (x₀ : X)
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {f : X → J} (hf : Measurable f) {w : I → ℝ} (hw : OnFace a w) :
    partitionVector f (atomicDraw x a x₀ w) = groupMass (f ∘ x) w := by
  funext j
  have hn : 0 ≤ groupMass (f ∘ x) w j :=
    Finset.sum_nonneg fun i _ => (hw.2 i.val).1
  rw [partitionVector, atomicDraw_coe x a x₀ hw, Measure.real,
    measure_atomicMass_preimage_eq_ofReal_groupMass x (fun i => (hw.2 i).1) hf,
      ENNReal.toReal_ofReal hn]

theorem partitionShape_eq_groupMass (x : I → X) (a : I → ℝ≥0)
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {f : X → J} (hf : Measurable f) :
    partitionShape f (atomicMass x (fun i => a i)) = groupMass (f ∘ x) a := by
  funext j
  rw [partitionShape,
      measure_atomicMass_preimage_eq_ofReal_groupMass x (fun i => (a i).coe_nonneg) hf]
  have h : groupMass (f ∘ x) (fun i => (a i : ℝ)) j = ((groupMass (f ∘ x) a j : ℝ≥0) : ℝ) := by
    simp [groupMass]
  rw [h, ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]

/-- Existence and uniqueness on arbitrary measurable spaces for a finite
atomic base, with no distinctness or singleton measurability required. -/
theorem existsUnique_dirichlet_atomic (x : I → X) (a : I → ℝ≥0) (ha : ∃ i, 0 < a i)
    {α : Measure X} [IsFiniteMeasure α] (hα : α = atomicMass x (fun i => a i)) :
    ∃! D : ProbabilityMeasure (ProbabilityMeasure X), IsDirichletProcess α (D : Measure _) := by
  classical
  obtain ⟨i,hi⟩ := ha
  let g := atomicDraw x a (x i)
  have hg : Measurable g := measurable_atomicDraw _ _ _
  let D : ProbabilityMeasure (ProbabilityMeasure X) :=
    ⟨(dirichletLaw a).map g, ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hd : IsDirichletProcess α (D : Measure _) := by
    constructor
    · rw [hα, measure_atomicMass_univ_eq x (fun k => (a k).coe_nonneg)]
      exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (show (0 : ℝ) < a i by exact_mod_cast hi)
        (Finset.single_le_sum (f := fun k => (a k : ℝ)) (fun k _ => (a k).coe_nonneg)
          (Finset.mem_univ i)))).ne'
    intro J _ _ _ f hf
    change ((dirichletLaw a).map g).map _ = _
    rw [Measure.map_map (measurable_partitionVector hf) hg, hα, partitionShape_eq_groupMass x a hf,
      ← dirichletLaw_groupMass]
    exact Measure.map_congr ((dirichletLaw_onFace (show ∃ k, 0 < a k from ⟨i,hi⟩)).mono
      (fun _ hw => partitionVector_eq_groupMass x a (x i) hf hw))
  exact ⟨D, hd, fun _ he => Subtype.ext (he.unique hd)⟩

end NonparametricBayes
