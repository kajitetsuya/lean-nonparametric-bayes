/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SmoothnessBox
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Measurability and support of constrained layer sampling
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Step 1, pp. 7–8. Compactness is sufficient for a Borel event.
The dual covariance inequality supplies a sufficient direction test.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric

variable {E : Type*} [NormedAddCommGroup E] {H : Set E} {r : ℝ}

theorem layer_closed (hc : IsCompact H) (hr : 0 ≤ r) :
    IsClosed (layerSet H r) := by
  rw [layerSet,← hc.cthickening_eq_biUnion_closedBall (by positivity : 0 ≤ 2*r)]
  exact isClosed_closedBall.inter isClosed_cthickening

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem conditioned_support (μ : Measure E) (hc : IsCompact H) (hr : 0 ≤ r) :
    ∀ᵐ y ∂ProbabilityTheory.cond μ (layerSet H r),
      ‖y‖ ≤ 1 ∧ ∃ f ∈ H, dist y f ≤ 2*r := by
  filter_upwards [ae_cond_mem (layer_closed hc hr).measurableSet] with y hy
  obtain ⟨f,hf,hg⟩ := mem_iUnion₂.mp hy.2
  exact ⟨by simpa [mem_closedBall] using hy.1,f,hf,mem_closedBall.mp hg⟩

variable [NormedSpace ℝ E] [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]

theorem concentrates_dual {f : E} {t : ℝ} (hc : (∫ x, x ∂μ) = 0)
    (h : ∀ A : ℝ, t < A → ∃ b : ℝ, 0 ≤ b ∧ ∃ g : E, dist f g ≤ r ∧
      (∀ L : StrongDual ℝ E, |L g| ≤ b*dualSize μ L) ∧
      ENNReal.ofReal (exp (b^2/2-A)) ≤ μ (closedBall 0 r)) :
    Concentrates μ f r t := by
  intro A ha
  obtain ⟨b,hb,g,hg,hd,hm⟩ := h A ha
  refine ⟨b,⟨g,(shiftBody_closure_iff hc hb).mpr hd,hg⟩,?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl hm)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show -(b^2/2)+(b^2/2-A) = -A by ring]

end NonparametricBayes.DeepGaussianProcess
