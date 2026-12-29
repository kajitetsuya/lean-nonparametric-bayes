/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BracketSupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of lower-orthant probabilities
Corrected marginal hypothesis for the multivariate conclusion of
GV (2017), Theorem 4.15, p. 73 and Proposition A.11, p. 513.
The coordinates are arbitrary continuous statistics into an ordered space.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes

variable {I T X : Type*} [Fintype I] [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {g : I → X → T} {P : Measure X} [IsFiniteMeasure P]

/-- Simultaneous lower cuts at a vector of thresholds. -/
def lowerCuts (g : I → X → T) (t : I → T) : Set X := {x | ∀ i, g i x ≤ t i}

omit [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] in
theorem lowerCuts_eq (g : I → X → T) (t : I → T) :
    lowerCuts g t = ⋂ i ∈ Finset.univ, g i ⁻¹' Iic (t i) := by
  ext
  simp [lowerCuts]

theorem measurableSet_lowerCuts (hg : ∀ i, Continuous (g i)) (t : I → T) :
    MeasurableSet (lowerCuts g t) := by
  rw [lowerCuts_eq]
  exact MeasurableSet.biInter Finset.univ.countable_toSet fun i _ =>
    (isClosed_Iic.preimage (hg i)).measurableSet

omit [IsFiniteMeasure P] [OpensMeasurableSpace X] in
theorem measure_frontier_lowerCuts_eq_zero (hg : ∀ i, Continuous (g i))
    (hp : ∀ i t, P {x | g i x = t} = 0) (t : I → T) :
    P (frontier (lowerCuts g t)) = 0 := by
  rw [lowerCuts_eq]
  refine measure_frontier_iInter_eq_zero P _ (fun i => ?_) _
  apply measure_mono_null _ (hp i (t i))
  exact ((hg i).frontier_preimage_subset _).trans (preimage_mono (frontier_Iic_subset _))

/-- Null coordinate level sets imply continuity of the multivariate
distribution of the statistics. Dependence between statistics is arbitrary. -/
theorem continuous_lowerCuts_mass [FirstCountableTopology T] (hg : ∀ i, Continuous (g i))
    (hp : ∀ i t, P {x | g i x = t} = 0) :
    Continuous (fun t => P.real (lowerCuts g t)) := by
  classical
  let F := fun (t : I → T) => (lowerCuts g t).indicator (fun _ => (1 : ℝ))
  have he (t) : P.real (lowerCuts g t) = ∫ x, F t x ∂P := by
    unfold F
    rw [integral_indicator (measurableSet_lowerCuts hg _), setIntegral_const, smul_eq_mul, mul_one]
  simp only [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (μ := P) (F := F)
    (f := F t) (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun u => (measurable_const.indicator (measurableSet_lowerCuts hg u)).aestronglyMeasurable
  · refine .of_forall fun u => .of_forall fun x => ?_
    by_cases h : x ∈ lowerCuts g u <;> simp [F,h]
  have hn : ∀ᵐ x ∂P, ∀ i, g i x ≠ t i := ae_all_iff.mpr fun i => by
    rw [ae_iff]
    simpa using hp i (t i)
  filter_upwards [hn] with x hx
  have hw : ∀ᶠ u in 𝓝 t, ∀ i, (g i x ≤ u i ↔ g i x ≤ t i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).lt_or_gt with h|h
    · filter_upwards [(continuous_apply i).continuousAt.eventually (Ioi_mem_nhds h)] with u hu
      exact iff_of_true (le_of_lt hu) h.le
    · filter_upwards [(continuous_apply i).continuousAt.eventually (Iio_mem_nhds h)] with u hu
      exact iff_of_false (not_le_of_gt hu) h.not_ge
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with u hu
  have hz : x ∈ lowerCuts g u ↔ x ∈ lowerCuts g t := forall_congr' hu
  simp only [F, indicator_apply, hz]

end NonparametricBayes
