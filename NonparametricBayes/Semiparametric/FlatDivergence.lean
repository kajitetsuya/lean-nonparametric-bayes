/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CompactDivergence
public import NonparametricBayes.Semiparametric.VectorFields
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The divergence with respect to a density on a vector space
Rosa (2026), arXiv:2609.37939v1, Section 2.1, PDF p. 4–5. For a continuously differentiable, positive prior density on a finite-dimensional space, the divergence of a field with respect to the prior is the usual divergence plus the derivative of the log density along the field. The prior measure may be improper.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.FlatDivergence
open VectorFields CompactDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative along a field on a vector space. -/
theorem along_eq (u : E → E) (f : E → ℝ) (x : E) : along (I := 𝓘(ℝ,E)) u f x = fderiv ℝ f x (u x) := by
  unfold along
  rw [mfderiv_eq_fderiv]
  rfl

/-- The divergence of a field with respect to a density. -/
def weighted (ρ : E → ℝ) (u : E → E) (x : E) : ℝ := divergence u x+(ρ x)⁻¹*fderiv ℝ ρ x (u x)

variable [FiniteDimensional ℝ E] {ρ : E → ℝ} {u : E → E}

/-- The divergence with respect to a density is the divergence of the density times the field, divided by the density. -/
theorem weighted_eq (hρ : ContDiff ℝ 1 ρ) (h₀ : ∀ x, 0 < ρ x) (hu : ContDiff ℝ 1 u) (x : E) : ρ x*weighted ρ u x = divergence (fun y => ρ y • u y) x := by
  rw [divergence_smul (hρ.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x),weighted,mul_add,mul_inv_cancel_left₀ (h₀ x).ne',add_comm]

omit [FiniteDimensional ℝ E] in
theorem weighted_eq_divergence (h₀ : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ) (x : E) : weighted ρ u x =
    divergence u x+fderiv ℝ (fun y => Real.log (ρ y)) x (u x) := by
  rw [weighted,((hρ.differentiable one_ne_zero x).hasFDerivAt.log (h₀ x).ne').fderiv]
  rfl

theorem continuous_divergence (hu : ContDiff ℝ 1 u) : Continuous (divergence u) :=
  (LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))).continuous.comp (hu.continuous_fderiv one_ne_zero)

theorem continuous_weighted (hρ : ContDiff ℝ 1 ρ) (h₀ : ∀ x, 0 < ρ x) (hu : ContDiff ℝ 1 u) : Continuous (weighted ρ u) :=
  (continuous_divergence hu).add ((hρ.continuous.inv₀ fun x => (h₀ x).ne').mul ((hρ.continuous_fderiv one_ne_zero).clm_apply hu.continuous))

/-- **The divergence theorem** for a prior measure with a positive, continuously differentiable density. -/
theorem isDivergence [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] (hρ : ContDiff ℝ 1 ρ) (h₀ : ∀ x, 0 < ρ x) (hu : ContDiff ℝ 1 u) :
    IsDivergence (I := 𝓘(ℝ,E)) (ν.withDensity fun x => ENNReal.ofReal (ρ x)) u (weighted ρ u) := by
  refine ⟨continuous_weighted hρ h₀ hu,fun χ hχ hc => ?_⟩
  have hχ₁ : ContDiff ℝ 1 χ := contMDiff_iff_contDiff.mp hχ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_cutoff (ν := ν) isOpen_univ hχ₁ hc (subset_univ _) (hρ.smul hu).contDiffOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (ρ x)).toReal • (along (I := 𝓘(ℝ,E)) u χ x+χ x*weighted ρ u x) = fderiv ℝ χ x (ρ x • u x)+χ x*divergence (fun y => ρ y • u y) x
  rw [ENNReal.toReal_ofReal (h₀ x).le,along_eq,← weighted_eq hρ h₀ hu,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end NonparametricBayes.FlatDivergence
end
