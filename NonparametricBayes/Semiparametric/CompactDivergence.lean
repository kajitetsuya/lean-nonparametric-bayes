/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The divergence theorem for fields with compact support
Used for Rosa (2026), arXiv:2609.37939v1, Section 2.1, PDF p. 4–5. On a finite-dimensional space, the trace of the derivative of a continuously differentiable field with compact support has integral zero. The field may be defined on an open set only, if a cutoff has compact support in the set.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CompactDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The divergence of a field in coordinates. -/
def divergence (u : E → E) (x : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ u x).toLinearMap

/-- The derivative of a function with compact support has integral zero. -/
theorem integral_fderiv {u : E → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : ∫ x, fderiv ℝ u x ∂ν = 0 := by
  have hi : Integrable (fderiv ℝ u) ν := (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  ext v
  rw [ContinuousLinearMap.integral_apply hi]
  have hd := hu.differentiable one_ne_zero
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := ν) (f := fun _ : E => (1 : ℝ)) (f' := fun _ => 0) (g := u) (g' := fun x => fderiv ℝ u x v) (v := v) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp) (by simpa using hi.apply_continuousLinearMap v) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => by simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v) (fun x _ => (hd x).hasFDerivAt.hasLineDerivAt v)
  simpa using h

theorem integral_divergence {u : E → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : ∫ x, divergence u x ∂ν = 0 := by
  have hi : Integrable (fderiv ℝ u) ν := (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  have h : ∫ x, L (fderiv ℝ u x) ∂ν = L (∫ x, fderiv ℝ u x ∂ν) := L.integral_comp_comm hi
  rw [integral_fderiv hu hc,map_zero] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
theorem divergence_smul {χ : E → ℝ} {u : E → E} {x : E} (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) : divergence (fun x => χ x • u x) x = fderiv ℝ χ x (u x)+χ x*divergence u x := by
  unfold divergence
  rw [fderiv_fun_smul hχ hu]
  have h : LinearMap.trace ℝ E ((fderiv ℝ χ x).smulRight (u x)).toLinearMap = fderiv ℝ χ x (u x) := LinearMap.trace_smulRight _ _
  simp only [ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,map_add,map_smul,smul_eq_mul]
  rw [h,add_comm]

/-- **The divergence theorem** for a field on an open set and a cutoff with compact support in the set. -/
theorem integral_cutoff {U : Set E} (hU : IsOpen U) {χ : E → ℝ} {u : E → E} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    ∫ x, (fderiv ℝ χ x (u x)+χ x*divergence u x) ∂ν = 0 := by
  have h₁ : ContDiff ℝ 1 fun x => χ x • u x := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hu.contDiffAt (hU.mem_nhds (hs hx)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy]
      exact zero_smul ℝ _
  rw [← integral_divergence (ν := ν) h₁ hc.smul_right]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport χ
  · exact (divergence_smul (hχ.differentiable one_ne_zero x) ((hu.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero)).symm
  · have h₂ := notMem_tsupport_iff_eventuallyEq.mp hx
    have h₃ : (fun x => χ x • u x) =ᶠ[𝓝 x] fun _ => (0 : E) := h₂.mono fun y hy => by
      simp only
      rw [hy]
      exact zero_smul ℝ _
    simp only [divergence]
    rw [h₃.fderiv_eq,h₂.fderiv_eq,h₂.eq_of_nhds]
    simp

end NonparametricBayes.CompactDivergence
end
