/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SteinTheorem
public import NonparametricBayes.Semiparametric.ManifoldDivergence

/-! # The Stein bound for a prior with a density in charts
Rosa (2026), arXiv:2609.37939v1, Theorem 1, PDF p. 9. The prior measure has a positive, continuously differentiable density in every chart, and the divergence of the field is given in coordinates. The divergence theorem then holds, and the bound of the paper follows. The likelihood, the functional, and the field may depend on the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.SteinManifold
open VectorFields ChartDivergence SteinTheorem TestFunctions

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {P₀ : Measure M} [IsFiniteMeasureOnCompacts P₀] {V : ∀ x : M, TangentSpace I x} {δ l Φ χ : M → ℝ} {ρ : M → E → ℝ}

/-- The conditions of the general theorem hold for a prior with a density in charts. -/
theorem setting (hV : Continuous fun x => (⟨x,V x⟩ : TangentBundle I M)) (hδ : Continuous δ) (h : ∀ p, Coordinates ν P₀ V δ p (ρ p)) (hl : ContMDiff I 𝓘(ℝ,ℝ) 1 l) (hP : Proper P₀ l)
    (hΦ : ContMDiff I 𝓘(ℝ,ℝ) 1 Φ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) 1 χ) (hc : HasCompactSupport χ) (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1) : Setting P₀ V δ l Φ χ :=
  ⟨hV,ManifoldDivergence.isDivergence hV hδ h,hl,hP,hΦ,hχ,hc,h₀,h₁⟩

end NonparametricBayes.SteinManifold
end
