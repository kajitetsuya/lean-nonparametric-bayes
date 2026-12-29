/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CompactDivergence
public import NonparametricBayes.Semiparametric.VectorFields
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The divergence in charts
Rosa (2026), arXiv:2609.37939v1, Section 2.1, PDF p. 4–5. On a manifold without boundary, let a measure have a positive, continuously differentiable density in every chart, such as the volume measure of a Riemannian metric times a positive function. The divergence of a continuously differentiable field is given in coordinates by the divergence of the density times the field, divided by the density. A function with these coordinate expressions satisfies the divergence theorem for functions with compact support.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.ChartDivergence
open VectorFields CompactDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The components of a field in a chart. -/
def components (V : ∀ x : M, TangentSpace I x) (p : M) (y : E) : E := (mfderiv I 𝓘(ℝ,E) (extChartAt I p) ((extChartAt I p).symm y) : TangentSpace I ((extChartAt I p).symm y) → E) (V ((extChartAt I p).symm y))

/-- The coordinate expressions of a measure, a field, and its divergence in a chart. The function `ρ` is the density of the measure in coordinates. -/
structure Coordinates [FiniteDimensional ℝ E] [MeasurableSpace E] [MeasurableSpace M] (ν : Measure E) (μ : Measure M) (V : ∀ x : M, TangentSpace I x) (δ : M → ℝ) (p : M) (ρ : E → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 ρ (extChartAt I p).target
  pos : ∀ y ∈ (extChartAt I p).target, 0 < ρ y
  measure : (μ.restrict (extChartAt I p).source).map (extChartAt I p) = (ν.restrict (extChartAt I p).target).withDensity fun y => ENNReal.ofReal (ρ y)
  field : ContDiffOn ℝ 1 (components V p) (extChartAt I p).target
  divergence : ∀ y ∈ (extChartAt I p).target, ρ y*δ ((extChartAt I p).symm y) = divergence (fun z => ρ z • components V p z) y

variable [IsManifold I 1 M] [I.Boundaryless]

/-- A function with support in a chart, in coordinates. -/
def pull (I : ModelWithCorners ℝ E H) (p : M) (χ : M → ℝ) : E → ℝ := (extChartAt I p).target.indicator fun y => χ ((extChartAt I p).symm y)

omit [IsManifold I 1 M] [I.Boundaryless] in
theorem pull_tsupport [T2Space M] {p : M} {χ : M → ℝ} (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (extChartAt I p).source) :
    HasCompactSupport (pull I p χ) ∧ tsupport (pull I p χ) ⊆ (extChartAt I p).target := by
  have h₁ : IsCompact (extChartAt I p '' tsupport χ) := hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt p).mono hs)
  have h₂ : tsupport (pull I p χ) ⊆ extChartAt I p '' tsupport χ := by
    refine closure_minimal (fun y hy => ?_) h₁.isClosed
    have hy₁ : y ∈ (extChartAt I p).target := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    rw [Function.mem_support,pull,indicator_of_mem hy₁] at hy
    exact ⟨(extChartAt I p).symm y,subset_tsupport _ hy,(extChartAt I p).right_inv hy₁⟩
  exact ⟨h₁.of_isClosed_subset (isClosed_tsupport _) h₂,h₂.trans (by rintro _ ⟨x,hx,rfl⟩; exact (extChartAt I p).map_source (hs hx))⟩

theorem contDiff_pull_smooth [T2Space M] {p : M} {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (extChartAt I p).source) :
      ContDiff ℝ 1 (pull I p χ) := by
  have h₁ : ContDiffOn ℝ 1 (fun y => χ ((extChartAt I p).symm y)) (extChartAt I p).target := contMDiffOn_iff_contDiffOn.mp (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ tsupport (pull I p χ)
  · have h₂ := (pull_tsupport hc hs).2 hy
    have h₃ := (isOpen_extChartAt_target p).mem_nhds h₂
    refine (h₁.contDiffAt h₃).congr_of_eventuallyEq ?_
    filter_upwards [h₃] with z hz
    exact indicator_of_mem hz _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

/-- The derivative along a field in coordinates. -/
theorem along_eq_fderiv_real [T2Space M] {V : ∀ x : M, TangentSpace I x} {p : M} {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) 1 χ) (hc : HasCompactSupport χ)
      (hs : tsupport χ ⊆ (extChartAt I p).source) {y : E} (hy : y ∈ (extChartAt I p).target) :
    along V χ ((extChartAt I p).symm y) = fderiv ℝ (pull I p χ) y (components V p y) := by
  set x := (extChartAt I p).symm y with hx
  have hx₁ : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hx₂ : extChartAt I p x = y := (extChartAt I p).right_inv hy
  have h₁ : χ =ᶠ[𝓝 x] pull I p χ ∘ extChartAt I p := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx₁] with z hz
    rw [Function.comp_apply,pull,indicator_of_mem ((extChartAt I p).map_source hz),(extChartAt I p).left_inv hz]
  have h₂ : HasMFDerivAt I 𝓘(ℝ,E) (extChartAt I p) x (mfderiv I 𝓘(ℝ,E) (extChartAt I p) x) := (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx₁)).hasMFDerivAt
  have h₃ : HasFDerivAt (pull I p χ) (fderiv ℝ (pull I p χ) y) (extChartAt I p x) := by
    rw [hx₂]
    exact ((contDiff_pull_smooth hχ hc hs).differentiable one_ne_zero y).hasFDerivAt
  have h₄ := (h₃.hasMFDerivAt.comp x h₂).congr_of_eventuallyEq h₁
  unfold along
  rw [h₄.mfderiv]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} {V : ∀ x : M, TangentSpace I x} {δ : M → ℝ}

/-- The divergence theorem for functions with support in one chart. -/
theorem Coordinates.integral_along_add_eq_zero [T2Space M] {p : M} {ρ : E → ℝ}
    (h : Coordinates ν μ V δ p ρ) (hV : Continuous fun x => (⟨x,V x⟩ : TangentBundle I M))
      (hδ : Continuous δ) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) 1 χ) (hc : HasCompactSupport χ)
        (hs : tsupport χ ⊆ (extChartAt I p).source) :
    ∫ x, (along V χ x+χ x*δ x) ∂μ = 0 := by
  have hU : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  have hS : IsOpen (extChartAt I p).source := isOpen_extChartAt_source p
  have hg : Continuous fun x => along V χ x+χ x*δ x := (continuous_along hV hχ).add (hχ.continuous.mul hδ)
  have h₁ : ∫ x, (along V χ x+χ x*δ x) ∂μ = ∫ x in (extChartAt I p).source, (along V χ x+χ x*δ x) ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h₂ : x ∉ tsupport χ := fun h => hx (hs h)
    rw [along_support x h₂,image_eq_zero_of_notMem_tsupport h₂,zero_mul,add_zero]
  have h₂ : ∫ x in (extChartAt I p).source, (along V χ x+χ x*δ x) ∂μ = ∫ y, (along V χ ((extChartAt I p).symm y)+χ ((extChartAt I p).symm y)*δ ((extChartAt I p).symm y)) ∂(μ.restrict (extChartAt I p).source).map (extChartAt I p) := by
    rw [integral_map ((continuousOn_extChartAt p).aemeasurable hS.measurableSet)]
    · refine setIntegral_congr_fun hS.measurableSet fun x hx => ?_
      simp only [(extChartAt I p).left_inv hx]
    · rw [h.measure]
      exact ((hg.comp_continuousOn (continuousOn_extChartAt_symm p)).aestronglyMeasurable hU.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hρ : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (ν.restrict (extChartAt I p).target) := (h.smooth.continuousOn.aemeasurable hU.measurableSet).ennreal_ofReal
  have hc₁ := pull_tsupport hc hs
  have h₃ :=
      integral_cutoff (ν := ν) hU (contDiff_pull_smooth hχ hc hs) hc₁.1 hc₁.2
        (h.smooth.smul h.field)
  rw [h₁,h₂,h.measure,integral_withDensity_eq_integral_toReal_smul₀ hρ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← h₃]
  have h₄ : ∫ y, (fderiv ℝ (pull I p χ) y (ρ y • components V p y)+pull I p χ y*CompactDivergence.divergence (fun z => ρ z • components V p z) y) ∂ν = ∫ y in (extChartAt I p).target, (fderiv ℝ (pull I p χ) y (ρ y • components V p y)+pull I p χ y*CompactDivergence.divergence (fun z => ρ z • components V p z) y) ∂ν := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have h₅ := notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hc₁.2 h)
    rw [h₅.fderiv_eq,h₅.eq_of_nhds]
    simp
  refine Eq.trans ?_ h₄.symm
  refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
  rw [ENNReal.toReal_ofReal (h.pos y hy).le,along_eq_fderiv_real hχ hc hs hy,← h.divergence y hy,
      map_smul,pull,indicator_of_mem hy,smul_eq_mul,smul_eq_mul]
  ring

end NonparametricBayes.ChartDivergence
end
