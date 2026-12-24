/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Divergence of a vector field with respect to a measure
Rosa (2026), arXiv:2609.37939v1, Section 2.1, PDF p. 4–5. The divergence of a vector field with respect to a measure on a manifold is characterized by the divergence theorem for continuously differentiable functions with compact support. If the measure is multiplied by the exponential of a function, then the derivative of the function along the field is added to the divergence. So the divergence for the posterior law is the divergence for the prior law plus the derivative of the log likelihood.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a function along a vector field. -/
def along (V : ∀ x : M, TangentSpace I x) (f : M → ℝ) (x : M) : ℝ := (mfderiv I 𝓘(ℝ,ℝ) f x : TangentSpace I x → ℝ) (V x)

variable {V : ∀ x : M, TangentSpace I x} {f g : M → ℝ}

theorem contMDiff_mul (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ,ℝ) 1 g) : ContMDiff I 𝓘(ℝ,ℝ) 1 fun x => f x*g x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).comp_contMDiff (hf.prodMk_space hg)

theorem along_mul (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ,ℝ) 1 g) (x : M) : along V (fun x => f x*g x) x = f x*along V g x+g x*along V f x := by
  have h := ((hf.mdifferentiable one_ne_zero x).hasMFDerivAt.mul (hg.mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
  unfold along
  change (mfderiv I 𝓘(ℝ,ℝ) (f*g) x : TangentSpace I x → ℝ) (V x) = _
  rw [h]
  rfl

theorem along_comp {φ : ℝ → ℝ} {φ' : ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (x : M) (hφ : HasDerivAt φ φ' (f x)) : along V (fun x => φ (f x)) x = φ'*along V f x := by
  have h := (hφ.hasFDerivAt.hasMFDerivAt.comp x (hf.mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
  unfold along
  change (mfderiv I 𝓘(ℝ,ℝ) (φ ∘ f) x : TangentSpace I x → ℝ) (V x) = _
  rw [h]
  exact mul_comm (along V f x) φ'

theorem along_sub_mul (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ,ℝ) 1 g) {c : ℝ} (x : M) : along V (fun x => f x-c*g x) x = along V f x-c*along V g x := by
  have h := ((hf.mdifferentiable one_ne_zero x).hasMFDerivAt.sub ((hg.mdifferentiable one_ne_zero x).hasMFDerivAt.const_smul c)).mfderiv
  unfold along
  change (mfderiv I 𝓘(ℝ,ℝ) (f-c • g) x : TangentSpace I x → ℝ) (V x) = _
  rw [h]
  rfl

/-- The derivative along a field vanishes outside the support. -/
theorem along_support (x : M) (hx : x ∉ tsupport f) : along V f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have h₁ : HasMFDerivAt I 𝓘(ℝ,ℝ) f x (0 : TangentSpace I x →L[ℝ] ℝ) := (hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h
  unfold along
  rw [h₁.mfderiv]
  rfl

/-- The derivative of a continuously differentiable function along a continuous vector field is continuous. -/
theorem continuous_along [IsManifold I 1 M] (hV : Continuous fun x => (⟨x,V x⟩ : TangentBundle I M)) (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) : Continuous (along V f) := by
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous.comp ((hf.continuous_tangentMap le_rfl).comp hV)
  exact continuous_snd.comp h

/-- A continuous function is the divergence of a vector field with respect to a measure if the divergence theorem holds for all continuously differentiable functions with compact support. -/
structure IsDivergence [MeasurableSpace M] (μ : Measure M) (V : ∀ x : M, TangentSpace I x) (δ : M → ℝ) : Prop where
  continuous : Continuous δ
  parts : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) 1 χ → HasCompactSupport χ → ∫ x, (along V χ x+χ x*δ x) ∂μ = 0

variable [MeasurableSpace M] {μ : Measure M} {δ : M → ℝ}

theorem IsDivergence.smul (h : IsDivergence μ V δ) (c : ℝ≥0∞) : IsDivergence (c • μ) V δ :=
  ⟨h.continuous,fun χ h₁ h₂ => by rw [integral_smul_measure,h.parts χ h₁ h₂,smul_zero]⟩

/-- **The divergence with respect to a measure with an exponential density.** -/
theorem IsDivergence.tilt [OpensMeasurableSpace M] (h : IsDivergence μ V δ) {l : M → ℝ} (hl : ContMDiff I 𝓘(ℝ,ℝ) 1 l) (hc : Continuous (along V l)) :
    IsDivergence (μ.withDensity fun x => ENNReal.ofReal (Real.exp (l x))) V (fun x => δ x+along V l x) := by
  refine ⟨h.continuous.add hc,fun χ h₁ h₂ => ?_⟩
  have he : ContMDiff I 𝓘(ℝ,ℝ) 1 fun x => Real.exp (l x) := Real.contDiff_exp.comp_contMDiff hl
  have h₃ := h.parts (fun x => χ x*Real.exp (l x)) (contMDiff_mul h₁ he) h₂.mul_right
  have hm : Measurable fun x => Real.toNNReal (Real.exp (l x)) := (Real.continuous_exp.comp hl.continuous).measurable.real_toNNReal
  change ∫ x, (along V χ x+χ x*(δ x+along V l x)) ∂(μ.withDensity fun x => ((Real.toNNReal (Real.exp (l x)) : ℝ≥0) : ℝ≥0∞)) = 0
  rw [integral_withDensity_eq_integral_smul hm,← h₃]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [along_mul h₁ he,along_comp hl x (Real.hasDerivAt_exp (l x)),NNReal.smul_def,Real.coe_toNNReal _ (Real.exp_pos _).le,smul_eq_mul]
  ring

end NonparametricBayes.VectorFields
end
