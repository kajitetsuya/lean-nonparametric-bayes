/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A Dirichlet law allowing zero cells

GV (2017), Definition 4.1, p. 59 and Appendix G, pp. 562–563.
We use the normalized-gamma construction as the definition. This avoids a
choice of coordinates for Lebesgue measure on a lower-dimensional face.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace NonparametricBayes

/-- Unit-rate gamma, extended at shape zero by a deterministic zero. -/
def gammaCell (a : ℝ≥0) : Measure ℝ :=
  if a = 0 then Measure.dirac 0 else gammaMeasure a 1

instance (a : ℝ≥0) : IsProbabilityMeasure (gammaCell a) := by
  unfold gammaCell
  split
  · infer_instance
  · rename_i ha
    exact isProbabilityMeasure_gammaMeasure (by exact_mod_cast (pos_iff_ne_zero.mpr ha)) zero_lt_one

/-- A positive shape yields a strictly positive weight. A zero cell never
acquires mass through the normalization. -/
theorem gammaCell_support (a : ℝ≥0) :
    ∀ᵐ y ∂gammaCell a, 0 ≤ y ∧ (0 < y ↔ 0 < a) := by
  by_cases ha : a = 0
  · simp [gammaCell, ha]
  have hpos : 0 < a := pos_iff_ne_zero.mpr ha
  have he : gammaCell a (Iic 0) = 0 := by
    rw [gammaCell, ite_eq_right ha, gammaMeasure, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hh : ∀ᵐ y ∂gammaCell a, 0 < y := by
    rw [ae_iff]
    simp only [not_lt]
    exact he
  filter_upwards [hh] with x hx using ⟨hx.le, iff_of_true hx hpos⟩

variable {I : Type*} [Fintype I]

/-- Normalize by total mass. Only used on the full-measure set of positive
totals when the parameter has a positive coordinate. -/
def proportions (y : I → ℝ) : I → ℝ := fun i => y i / ∑ j, y j

theorem measurable_proportions : Measurable (proportions (I := I)) := by
  unfold proportions
  fun_prop

/-- Distribution of proportions of independent unit-rate gamma weights.
The positive total condition is attached to simplex results. -/
def dirichletLaw (a : I → ℝ≥0) : Measure (I → ℝ) :=
  (Measure.pi (fun i => gammaCell (a i))).map proportions

instance (a : I → ℝ≥0) : IsProbabilityMeasure (dirichletLaw a) :=
  ⟨by rw [dirichletLaw, Measure.map_apply measurable_proportions MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The simplex face on which the law lives, including lower-dimensional
faces. The all-zero parameter is excluded. -/
def OnFace (a : I → ℝ≥0) (x : I → ℝ) : Prop :=
  (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i ∧ (0 < x i ↔ 0 < a i)

theorem measurableSet_onFace (a : I → ℝ≥0) : MeasurableSet {x | OnFace a x} := by
  unfold OnFace
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
    (MeasurableSet.iInter fun i => MeasurableSet.inter
      (measurableSet_le measurable_const (measurable_pi_apply i)) ?_)
  by_cases h : 0 < a i
  · simp only [h, iff_true]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · simp only [h, iff_false, not_lt]
    exact measurableSet_le (measurable_pi_apply i) measurable_const

theorem onFace_proportions {a : I → ℝ≥0} {y : I → ℝ} (ha : ∃ i, 0 < a i)
    (hy : ∀ i, 0 ≤ y i ∧ (0 < y i ↔ 0 < a i)) : OnFace a (proportions y) := by
  obtain ⟨i,hi⟩ := ha
  have hsum : 0 < ∑ j, y j := lt_of_lt_of_le ((hy i).2.mpr hi)
    (Finset.single_le_sum (f := y) (fun j _ => (hy j).1) (Finset.mem_univ i))
  constructor
  · unfold proportions
    rw [← Finset.sum_div, div_self hsum.ne']
  · intro j
    exact ⟨div_nonneg (hy j).1 hsum.le, (div_pos_iff_of_pos_right hsum).trans (hy j).2⟩

/-- Almost surely the positive coordinates are exactly those of the shape
vector, and the coordinates sum to one. -/
theorem dirichletLaw_onFace {a : I → ℝ≥0} (ha : ∃ i, 0 < a i) :
    ∀ᵐ x ∂dirichletLaw a, OnFace a x := by
  let P := fun i => gammaCell (a i)
  have h : ∀ᵐ y ∂Measure.pi P, ∀ i, 0 ≤ y i ∧ (0 < y i ↔ 0 < a i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval P i).ae (gammaCell_support _)
  rw [dirichletLaw, ae_map_iff measurable_proportions.aemeasurable (measurableSet_onFace a)]
  exact h.mono fun _ hy => onFace_proportions ha hy

end NonparametricBayes
