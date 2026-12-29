/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.WeightedKernels
public import NonparametricBayes.Posterior.Posterior
public import Mathlib.Probability.Kernel.Composition.CompProd

/-! # Bayes's formula with a mixing variable
GV (2017), Section 1.3, pp. 6–7. Suppose that the joint law of the data x and the parameter p is M(dx) Π(dθ) k(x,θ) Λ(x,θ;dp), where Λ is a Markov kernel. Then a posterior is obtained as follows. The variable θ has a density proportional to k(x,θ) with respect to Π, and the parameter has the law Λ(x,θ;·) given θ. No σ-finiteness of M is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.DominatedPosterior
open WeightedKernels

variable {X Θ P : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace P]

/-- The mixture of the kernels Λ over a variable θ with a density proportional to k. -/
def mixture (Pi : Measure Θ) [SFinite Pi] {k : X × Θ → ℝ≥0∞} (hk : Measurable k) (θ₀ : Θ) (L : Kernel (X × Θ) P) : Kernel X P :=
  (normalized (Kernel.const X Pi) hk θ₀ ⊗ₖ L).map Prod.snd

instance (Pi : Measure Θ) [SFinite Pi] {k : X × Θ → ℝ≥0∞} (hk : Measurable k) (θ₀ : Θ) (L : Kernel (X × Θ) P) [IsMarkovKernel L] : IsMarkovKernel (mixture Pi hk θ₀ L) := by
  unfold mixture
  exact Kernel.IsMarkovKernel.map _ measurable_snd

theorem lintegral_mixture (Pi : Measure Θ) [SFinite Pi] {k : X × Θ → ℝ≥0∞} (hk : Measurable k) (θ₀ : Θ) (L : Kernel (X × Θ) P) [IsMarkovKernel L] (x : X) {f : P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂mixture Pi hk θ₀ L x = ∫⁻ θ, ∫⁻ p, f p ∂L (x,θ) ∂normalized (Kernel.const X Pi) hk θ₀ x := by
  have h : Measurable fun q : Θ × P => f q.2 := hf.comp measurable_snd
  unfold mixture
  rw [Kernel.lintegral_map _ measurable_snd _ hf,Kernel.lintegral_compProd _ _ _ h]

/-- A mixture at a function of the data is a mixture with the substituted density and kernel. -/
theorem comap_mixture_eq_mixture {X' : Type*} [MeasurableSpace X'] (Pi : Measure Θ) [SFinite Pi]
    {k : X × Θ → ℝ≥0∞} (hk : Measurable k) (θ₀ : Θ) (L : Kernel (X × Θ) P) [IsMarkovKernel L]
      {g : X' → X} (hg : Measurable g) (hk' : Measurable fun p : X' × Θ => k (g p.1,p.2)) :
    (mixture Pi hk θ₀ L).comap g hg = mixture Pi hk' θ₀ (L.comap (fun p : X' × Θ => (g p.1,p.2)) ((hg.comp measurable_fst).prodMk measurable_snd)) := by
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Kernel.comap_apply,lintegral_mixture Pi hk θ₀ L (g x) hf,lintegral_mixture Pi hk' θ₀ _ x hf]
  rfl

/-- Bayes's formula with a mixing variable. -/
theorem posterior_of_joint {π : Measure P} [IsProbabilityMeasure π] {K : Kernel P X} [IsMarkovKernel K] {M : Measure X} {Pi : Measure Θ} [SFinite Pi] {k : X × Θ → ℝ≥0∞} (hk : Measurable k) (θ₀ : Θ) (L : Kernel (X × Θ) P) [IsMarkovKernel L]
    (h : ∀ F : X × P → ℝ≥0∞, Measurable F → ∫⁻ p, ∫⁻ x, F (x,p) ∂K p ∂π = ∫⁻ x, ∫⁻ θ, k (x,θ)*∫⁻ p, F (x,p) ∂L (x,θ) ∂Pi ∂M) :
    IsPosterior π K (mixture Pi hk θ₀ L) := by
  let m : X → ℝ≥0∞ := mass (Kernel.const X Pi) k
  have hm : Measurable m := measurable_mass _ hk
  have h₁ : ∀ᵐ x ∂M, m x ≠ ⊤ := by
    have h₂ := h (fun _ => 1) measurable_const
    simp only [lintegral_const,measure_univ,mul_one] at h₂
    refine (ae_lt_top hm ?_).mono fun x hx => hx.ne
    exact ne_of_eq_of_ne h₂.symm ENNReal.one_ne_top
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : P × X => F (p.2,p.1) := hF.comp measurable_swap
  have hH : Measurable fun x => ∫⁻ p, F (x,p) ∂mixture Pi hk θ₀ L x := hF.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hF,Measure.lintegral_bind K.aemeasurable hH.aemeasurable,lintegral_map hF measurable_swap]
  have hr : ∫⁻ p, F p.swap ∂(π ⊗ₘ K) = ∫⁻ p, ∫⁻ x, F (x,p) ∂K p ∂π := Measure.lintegral_compProd hF'
  refine (h _ (hH.comp measurable_fst)).trans (Eq.trans (lintegral_congr_ae (h₁.mono fun x hx => ?_)) ((h F hF).symm.trans hr.symm))
  have hG : Measurable fun θ => ∫⁻ p, F (x,p) ∂L (x,θ) := by
    have h₂ : Measurable fun q : Θ × P => F (x,q.2) := hF.comp (measurable_const.prodMk measurable_snd)
    exact h₂.lintegral_kernel_prod_right' (κ := L.comap (fun θ => (x,θ)) measurable_prodMk_left)
  have h₂ := lintegral_weight (κ := Kernel.const X Pi) hk θ₀ hx hG
  simp only [Kernel.const_apply] at h₂
  have h₃ : ∫⁻ p, F (x,p) ∂mixture Pi hk θ₀ L x = ∫⁻ θ, ∫⁻ p, F (x,p) ∂L (x,θ) ∂normalized (Kernel.const X Pi) hk θ₀ x := lintegral_mixture Pi hk θ₀ L x (hF.comp measurable_prodMk_left)
  beta_reduce
  rw [h₂,← h₃]
  simp only [Function.comp_apply,lintegral_const,measure_univ,mul_one]
  exact lintegral_mul_const _ (hk.comp measurable_prodMk_left)

end NonparametricBayes.DominatedPosterior
