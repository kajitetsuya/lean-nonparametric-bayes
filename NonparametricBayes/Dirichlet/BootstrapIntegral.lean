/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BayesianBootstrap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrating against the Bayesian bootstrap
GV (2017), §4.7, p. 95. A single exceptional set of exponential
weights works for every integrand. Locations may repeat.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {I X E : Type*} [Fintype I] [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]

/-- Bochner integral for measurable integrands on arbitrary spaces. -/
theorem integral_atomicMass (x : I → X) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f : X → E} (hf : StronglyMeasurable f) :
    ∫ t, f t ∂atomicMass x w = ∑ i, w i • f (x i) := by
  unfold atomicMass
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [integral_smul_measure, integral_dirac' _ _ hf, ENNReal.toReal_ofReal (hw i)])
  exact fun i _ => (integrable_dirac' hf (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- Measurable singletons allow completely arbitrary integrands here. -/
theorem integral_atomicMass_any [MeasurableSingletonClass X] (x : I → X)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (f : X → E) :
    ∫ t, f t ∂atomicMass x w = ∑ i, w i • f (x i) := by
  unfold atomicMass
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i)])
  exact fun i _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- Positivity and the simplex identity on a common event. -/
theorem ae_sum_pos_and_onFace_one (i : I) :
    ∀ᵐ y ∂Measure.pi (fun _ : I => expMeasure 1),
      0 < ∑ j, y j ∧ OnFace (fun _ => 1) (proportions y) := by
  let a := fun _ : I => (1 : ℝ≥0)
  have he : expMeasure 1 = gammaCell 1 := by simp [expMeasure,gammaCell]
  rw [he]
  let P := fun j => gammaCell (a j)
  have hh : ∀ᵐ y ∂Measure.pi P, ∀ j, 0 ≤ y j ∧ (0 < y j ↔ 0 < a j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval P j).ae (gammaCell_support _)
  filter_upwards [hh] with y hy
  exact ⟨lt_of_lt_of_le ((hy i).2.mpr zero_lt_one)
      (Finset.single_le_sum (f := y) (fun j _ => (hy j).1) (Finset.mem_univ i)),
    onFace_proportions (a := a) ⟨i,zero_lt_one⟩ hy⟩

/-- Equality for all observables simultaneously, with no countability
restriction on a downstream index class. -/
theorem bootstrap_integral_ae [MeasurableSingletonClass X] (x : I → X) (i : I) :
    ∀ᵐ y ∂Measure.pi (fun _ : I => expMeasure 1), 0 < ∑ j, y j ∧
      ∀ f : X → E, (∫ t, f t ∂(atomicDraw x (fun _ => 1) (x i) (proportions y) : Measure X)) =
        ∑ j, (y j / ∑ k, y k) • f (x j) := by
  filter_upwards [ae_sum_pos_and_onFace_one i] with y hy
  refine ⟨hy.1, fun f => ?_⟩
  rw [atomicDraw_coe x _ _ hy.2]
  exact integral_atomicMass_any x (fun j => (hy.2.2 j).1) f

end NonparametricBayes
