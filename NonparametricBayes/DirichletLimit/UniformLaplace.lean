/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.WitnessLimit

/-! # Uniform posterior Laplace transforms with empirical centering
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225, display (1.1). A common finite measurable witness works on every prescribed compact interval satisfying the exponent margin.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
open scoped Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Measure X} [IsProbabilityMeasure P]
    {α : Measure X} [IsFiniteMeasure α] {G : X → ℝ}
    {F : Set (X → ℝ)} {Z : ℕ → Ω → X} {C c T : ℝ}

/-- The posterior Laplace transforms converge almost surely to the Gaussian transforms, uniformly
over `f ∈ F` and `|t| ≤ T`, with a measurable bound on the error. -/
def UniformLaplace (μ : Measure Ω) (P : Measure X) (Z : ℕ → Ω → X)
    (Q : ℕ → Ω → Measure (ProbabilityMeasure X)) (F : Set (X → ℝ)) (T : ℝ) : Prop :=
  ∃ d : ℕ → Ω → ℝ, (∀ n, Measurable (d n)) ∧
    (∀ n ω, 0 ≤ d n ω) ∧
    (∀ n, 0 < n → ∀ ω, ∀ f ∈ F, ∀ t : ℝ, |t| ≤ T →
      Integrable (tilt (row Z n ω) f t) (Q n ω) ∧
      |transform (Q n ω) (row Z n ω) f t - exp (t^2*variance f P/2)| ≤ d n ω) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => d n ω) atTop (𝓝 0)

/-- The laws are specified pointwise. No class-valued posterior process
or joint measurability of a supremum is needed. Base zero is allowed. -/
theorem uniform_laplaceTransform_limit (hme : ∀ i, MeasurePreserving (Z i) μ P) (hind : iIndepFun Z μ)
    (Q : ℕ → Ω → Measure (ProbabilityMeasure X)) [∀ n ω, IsProbabilityMeasure (Q n ω)]
    (hq : ∀ n, 0 < n → ∀ ω, IsDirichletProcess
      (α + ∑ i, Measure.dirac (row Z n ω i)) (Q n ω))
    (hm : Measurable G) (hp : ∀ z, 0 ≤ G z) (hi : Integrable (fun z => G z^2) P)
    (hf : ∀ f ∈ F, Measurable f) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (he : EnvelopeTail α G C c) (hC : 0 ≤ C) (hc : 0 ≤ c) (hT : 0 < T)
    (hT' : c*T^2 < 1) (hl : UniformLaw μ P Z F)
    (hs : UniformLaw μ P Z (squares F)) : UniformLaplace μ P Z Q F T := by
  obtain ⟨u,hu,hu'⟩ := exists_between hT'
  let δ := (1-u)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hu')
  have hv : u+δ < 1 := by unfold δ;linarith
  have hu₀ := (mul_nonneg hc (sq_nonneg T)).trans hu.le
  have hi₁ := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  obtain ⟨d,hd,hd₁,hd₂⟩ := hl
  obtain ⟨e,he',he₁,he₂⟩ := hs
  let M := fun n ω => cap G (row Z n ω)
  let m := ∫ z, G z ∂P
  let q := ∫ z, G z^2 ∂P
  let B := fun n ω => witness n T (M n ω) m q (α.real univ) C c u δ (d n ω) (e n ω)
  have hb (n : ℕ) : Measurable (B n) :=
    measurable_witness (cap_measurable (fun i => (hme i).measurable) hm n)
      (hd n) (he' n) n T m q _ _ _ _ _
  refine ⟨fun n ω => ‖B n ω‖,fun n => (hb n).norm,fun _ _ => norm_nonneg _,?_,?_⟩
  · intro n hn ω f hmem t ht
    have hM := le_cap G (row Z n ω)
    exact ⟨(integrable_tilt_and_transform_le_coarse hn (hq n hn ω) he hm hp (hf _ hmem) (hg _ hmem)
        hM hT ht).1,
      (abs_transform_le_witness hn (hq n hn ω) he hm hp hi₁ hi (hf _ hmem) (hg _ hmem) hM
        hT ht hC hc hu₀ hδ hv (hd₁ n ω f hmem)
        (he₁ n ω _ ⟨f,hmem,rfl⟩)).trans (Real.le_norm_self _)⟩
  filter_upwards [ae_tendsto_cap_div_sqrt hme hind hm hi,hd₂,he₂] with ω hω h₁ h₂
  simpa only [norm_zero] using
    (tendsto_witness (M := fun n => M n ω) hω h₁ h₂ hu m q (α.real univ) C δ).norm

end NonparametricBayes.LaplaceTransform
