/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Aggregation
public import NonparametricBayes.Posterior.PartitionLaw

/-!
# Dirichlet processes on finitely many atoms
Finite-support case of GV (2017), Definition 4.1, p. 59.
Locations can coincide and need not be measurable singletons. The space itself
can be infinite. The construction uses only the finite grouping identity.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Measure with one nonnegative weight per index, adding weights at ties. -/
def atomicMass (x : I → X) (w : I → ℝ) : Measure X :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

theorem measurable_atomicMass (x : I → X) : Measurable (atomicMass x) := by
  apply Measure.measurable_of_measurable_coe
  intro s _
  simp only [atomicMass, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).ennreal_ofReal.mul measurable_const

theorem measure_atomicMass_univ_eq (x : I → X) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    atomicMass x w univ = ENNReal.ofReal (∑ i, w i) := by
  simp [atomicMass, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]

theorem measure_atomicMass_preimage_eq_ofReal_groupMass (x : I → X) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {f : X → J} (hf : Measurable f) (j : J) :
    atomicMass x w (f ⁻¹' {j}) = ENNReal.ofReal (groupMass (f ∘ x) w j) := by
  unfold groupMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i.val)]
  simp only [atomicMass, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hf (measurableSet_singleton j)), indicator_apply,
    mem_preimage, mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun i => (f ∘ x) i = j) (Finset.univ.filter (fun i => f (x i) = j)) (fun i => by simp) (fun i => ENNReal.ofReal (w i))

/-- A total measurable realization. The fallback is used off the simplex. -/
def atomicDraw (x : I → X) (a : I → ℝ≥0) (x₀ : X) (w : I → ℝ) : ProbabilityMeasure X :=
  if h : OnFace a w then
    ⟨atomicMass x w,
      ⟨by rw [measure_atomicMass_univ_eq x (fun i => (h.2 i).1), h.1, ENNReal.ofReal_one]⟩⟩
  else ⟨Measure.dirac x₀, inferInstance⟩

theorem measurable_atomicDraw (x : I → X) (a : I → ℝ≥0) (x₀ : X) :
    Measurable (atomicDraw x a x₀) := by
  refine Measurable.subtype_mk (f := fun w => (atomicDraw x a x₀ w : Measure X))
    (h := fun w => (atomicDraw x a x₀ w).property) ?_
  have he : (fun w => (atomicDraw x a x₀ w : Measure X)) =
      {w | OnFace a w}.piecewise (atomicMass x) (fun _ => Measure.dirac x₀) := by
    funext w
    by_cases h : OnFace a w <;> simp [atomicDraw, h]
  change Measurable (fun w => (atomicDraw x a x₀ w : Measure X))
  rw [he]
  exact Measurable.piecewise (measurableSet_onFace a) (measurable_atomicMass x)
    measurable_const

theorem atomicDraw_coe (x : I → X) (a : I → ℝ≥0) (x₀ : X) {w : I → ℝ} (hw : OnFace a w) :
    (atomicDraw x a x₀ w : Measure X) = atomicMass x w := by
  simp [atomicDraw, hw]

end NonparametricBayes
