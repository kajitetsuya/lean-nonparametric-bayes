/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes

/-!
# Measurable mixtures and countable histograms

GV (2017), §§2.3.2–3, p. 17. The input to the mixture can itself be any
Markov kernel, and the bin laws need no ambient Euclidean geometry.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Ω Θ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace X]

/-- Pointwise density of a mixture, with an arbitrary external parameter ω. -/
def mixtureDensity (G : Kernel Ω Θ) (p : X → Θ → ℝ≥0∞) (x : X) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ θ, p x θ ∂G ω

theorem measurable_mixtureDensity (G : Kernel Ω Θ) [IsSFiniteKernel G]
    {p : X → Θ → ℝ≥0∞} (hp : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (mixtureDensity G p)) := by
  have h : Measurable (fun y : (X × Ω) × Θ => p y.1.1 y.2) :=
    hp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact h.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft X G)

/-- A density representation need hold only mixing-almost everywhere for
each mixing law. -/
theorem mixture_eq_withDensity (G : Kernel Ω Θ) [IsSFiniteKernel G]
    {K : Kernel Θ X} {ν : Measure X} [SFinite ν]
    {p : X → Θ → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hk : ∀ ω, ∀ᵐ θ ∂G ω, K θ = ν.withDensity (fun x => p x θ)) (ω : Ω) :
    (K ∘ₖ G) ω = ν.withDensity (fun x => mixtureDensity G p x ω) :=
  predictive_eq_withDensity hp (hk ω)

/-- The mixture density integrates to one when the component and mixing laws are
probabilities. -/
theorem lintegral_mixtureDensity_eq_one (G : Kernel Ω Θ) [IsMarkovKernel G]
    {K : Kernel Θ X} [IsMarkovKernel K] {ν : Measure X} [SFinite ν]
    {p : X → Θ → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hk : ∀ ω, ∀ᵐ θ ∂G ω, K θ = ν.withDensity (fun x => p x θ)) (ω : Ω) :
    (∫⁻ x, mixtureDensity G p x ω ∂ν) = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← mixture_eq_withDensity G hp hk, measure_univ]

/-- Explicit posterior on the external parameter of a mixture. The latent
parameter is integrated out before normalization. GV (1.1) and §2.3.3. -/
theorem isPosterior_mixture (π : Measure Ω) [IsFiniteMeasure π]
    (G : Kernel Ω Θ) [IsMarkovKernel G] {K : Kernel Θ X} [IsMarkovKernel K]
    {ν : Measure X} [SFinite ν] {p : X → Θ → ℝ≥0∞}
    (hp : Measurable (Function.uncurry p))
    (hk : ∀ ω, ∀ᵐ θ ∂G ω, K θ = ν.withDensity (fun x => p x θ))
    (F : Kernel X Ω) [IsMarkovKernel F] :
    IsPosterior π (K ∘ₖ G) (updateKernel π (mixtureDensity G p)
      (measurable_mixtureDensity G hp) F) :=
  isPosterior_updateKernel (ν := ν) _ (.of_forall (mixture_eq_withDensity G hp hk)) _

variable {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- Normalize the reference measure separately on each cell. -/
def binKernel (ν : Measure X) (B : I → Set X) : Kernel I X where
  toFun i := (ν (B i))⁻¹ • ν.restrict (B i)
  measurable' := measurable_of_countable _

theorem isMarkovKernel_binKernel {ν : Measure X} {B : I → Set X}
    (h : ∀ i, ν (B i) ∈ Ioo 0 ∞) : IsMarkovKernel (binKernel ν B) where
  isProbabilityMeasure i := ⟨by
    rw [binKernel, Kernel.coe_mk, smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel (h i).1.ne' (h i).2.ne]⟩

theorem binKernel_eq_withDensity_indicator (ν : Measure X) {B : I → Set X}
    (hb : ∀ i, MeasurableSet (B i))
    (i : I) : binKernel ν B i = ν.withDensity ((B i).indicator (fun _ => (ν (B i))⁻¹)) := by
  rw [withDensity_indicator (hb i), withDensity_const]
  rfl

/-- For disjoint measurable cells, the histogram recovers every mixing mass,
including zero weights. No coverage assumption outside the cells is needed. -/
theorem measure_comp_binKernel_eq_measure_singleton (G : Kernel Ω I) (ν : Measure X) (B : I → Set X)
    (hb : ∀ i, MeasurableSet (B i)) (hs : Pairwise fun i j => Disjoint (B i) (B j))
    (h : ∀ i, ν (B i) ∈ Ioo 0 ∞) (ω : Ω) (i : I) :
    (binKernel ν B ∘ₖ G) ω (B i) = G ω {i} := by
  classical
  rw [Kernel.comp_apply' _ _ _ (hb i), ← lintegral_indicator_one (measurableSet_singleton i)]
  apply lintegral_congr
  intro j
  by_cases he : j = i
  · subst j
    simp [binKernel, Measure.restrict_apply (hb i), ENNReal.inv_mul_cancel (h i).1.ne' (h i).2.ne]
  · simp [binKernel, Measure.restrict_apply (hb i), disjoint_iff_inter_eq_empty.mp (hs (Ne.symm he)), he]

end NonparametricBayes
