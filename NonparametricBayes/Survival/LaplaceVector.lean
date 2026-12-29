/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceTight
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Convergence of random vectors from real Laplace transforms
If the Laplace transforms of probability measures on a finite-dimensional inner product space converge at every point to a finite Laplace transform of a probability measure, then the measures converge weakly to this measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace NonparametricBayes.LaplaceVector
open NonparametricBayes.FractionalPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Laplace transform at a vector. -/
def transform (P : Measure E) (v : E) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ v x)) ∂P

omit [FiniteDimensional ℝ E] in
theorem measurable_inner_left (v : E) : Measurable fun x : E => (inner ℝ v x : ℝ) := (continuous_const.inner continuous_id).measurable

/-- The law of the inner product with a vector. -/
def projected (P : ProbabilityMeasure E) (v : E) : ProbabilityMeasure ℝ := ⟨(P : Measure E).map fun x => inner ℝ v x,(Measure.isProbabilityMeasure_map_iff (measurable_inner_left v).aemeasurable).mpr inferInstance⟩

omit [FiniteDimensional ℝ E] in
theorem laplace_eq_transform (P : ProbabilityMeasure E) (v : E) (t : ℝ) :
    laplace (projected P v) t = transform (P : Measure E) (t • v) := by
  have h : ((projected P v : ProbabilityMeasure ℝ) : Measure ℝ) = (P : Measure E).map fun x => inner ℝ v x := rfl
  rw [laplace,h,lintegral_map (expo_measurable t) (measurable_inner_left v),transform]
  simp only [expo,real_inner_smul_left]

theorem tendsto_weak_of_transform {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hf : ∀ v, transform (Q : Measure E) v ≠ ⊤)
    (h : ∀ v, Tendsto (fun i => transform (P i : Measure E) v) atTop (𝓝 (transform (Q : Measure E) v))) : Tendsto P atTop (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro v
  have h₁ : Tendsto (fun i => projected (P i) v) atTop (𝓝 (projected Q v)) :=
      tendsto_weak_of_laplace (fun t => by
    rw [laplace_eq_transform]
    exact hf _) fun t => by
    simp only [laplace_eq_transform]
    exact h _
  have h₂ := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h₁) 1
  have e (R : ProbabilityMeasure E) : charFun ((projected R v : ProbabilityMeasure ℝ) : Measure ℝ) 1 = charFun (R : Measure E) v := by
    have h₃ : ((projected R v : ProbabilityMeasure ℝ) : Measure ℝ) = (R : Measure E).map fun x => inner ℝ v x := rfl
    rw [h₃,charFun_apply,charFun_apply,integral_map (measurable_inner_left v).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [real_inner_comm]
  simpa only [e] using h₂

end NonparametricBayes.LaplaceVector
end
