/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Posterior

/-! # Posteriors under a change of the parameter, an average of experiments, and a localization
GV (2017), Section 1.3, pp. 5–8, and Section 13.4, pp. 409–412. A posterior is carried over to a function of the parameter that determines the law of the data. It is unchanged if the experiment is drawn at random independently of the parameter. It can be checked separately on countably many events of the data that cover the sample space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.PosteriorTransfer

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {π : Measure A} [SFinite π] {K : Kernel A X} [IsSFiniteKernel K] {Q : Kernel X A} [IsSFiniteKernel Q]

/-- The two joint laws have the same integrals. -/
theorem isPosterior_iff : IsPosterior π K Q ↔ ∀ F : X × A → ℝ≥0∞, Measurable F → ∫⁻ p, ∫⁻ x, F (x,p) ∂K p ∂π = ∫⁻ p, ∫⁻ x, ∫⁻ q, F (x,q) ∂Q x ∂K p ∂π := by
  have h₁ {F : X × A → ℝ≥0∞} (hF : Measurable F) : ∫⁻ z, F z ∂((K ∘ₘ π) ⊗ₘ Q) = ∫⁻ p, ∫⁻ x, ∫⁻ q, F (x,q) ∂Q x ∂K p ∂π := by
    rw [Measure.lintegral_compProd hF,Measure.lintegral_bind K.aemeasurable hF.lintegral_kernel_prod_right'.aemeasurable]
  have h₂ {F : X × A → ℝ≥0∞} (hF : Measurable F) : ∫⁻ z, F z ∂((π ⊗ₘ K).map Prod.swap) = ∫⁻ p, ∫⁻ x, F (x,p) ∂K p ∂π := by
    have h : Measurable fun q : A × X => F q.swap := hF.comp measurable_swap
    rw [lintegral_map hF measurable_swap,Measure.lintegral_compProd h]
    rfl
  constructor
  · intro h F hF
    rw [← h₁ hF,← h₂ hF,show (K ∘ₘ π) ⊗ₘ Q = _ from h]
  · intro h
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [h₁ hF,h₂ hF,h F hF]

/-- The posterior of a function of the parameter that determines the law of the data. -/
theorem map {B : Type*} [MeasurableSpace B] (h : IsPosterior π K Q) {φ : A → B} (hφ : Measurable φ) (K' : Kernel B X) [IsSFiniteKernel K'] (hK : ∀ᵐ p ∂π, K p = K' (φ p)) :
    IsPosterior (π.map φ) K' (Q.map φ) := by
  refine isPosterior_iff.mpr fun F hF => ?_
  have m₁ : Measurable fun p : B => ∫⁻ x, F (x,p) ∂K' p := (hF.comp measurable_swap).lintegral_kernel_prod_right'
  have m₂ : Measurable fun p : B => ∫⁻ x, ∫⁻ q, F (x,q) ∂Q.map φ x ∂K' p := hF.lintegral_kernel_prod_right'.lintegral_kernel
  have m₃ : Measurable fun z : X × A => F (z.1,φ z.2) := hF.comp (measurable_fst.prodMk (hφ.comp measurable_snd))
  rw [lintegral_map m₁ hφ,lintegral_map m₂ hφ]
  have h₁ := isPosterior_iff.mp h _ m₃
  calc _ = ∫⁻ p, ∫⁻ x, F (x,φ p) ∂K p ∂π := lintegral_congr_ae (hK.mono fun p hp => by beta_reduce; rw [hp])
    _ = _ := h₁
    _ = _ := lintegral_congr_ae (hK.mono fun p hp => by
      beta_reduce
      rw [hp]
      exact lintegral_congr fun x => (Kernel.lintegral_map _ hφ x (hF.comp measurable_prodMk_left)).symm)

/-- The experiment with a random index of law G, which is independent of the parameter. -/
def averaged {W : Type*} [MeasurableSpace W] (G : Measure W) [SFinite G] (J : Kernel (W × A) X) : Kernel A X := J ∘ₖ (Kernel.const A G ×ₖ Kernel.id)

instance {W : Type*} [MeasurableSpace W] (G : Measure W) [IsProbabilityMeasure G] (J : Kernel (W × A) X) [IsMarkovKernel J] : IsMarkovKernel (averaged G J) := by unfold averaged; infer_instance

theorem lintegral_averaged {W : Type*} [MeasurableSpace W] (G : Measure W) [SFinite G] (J : Kernel (W × A) X) [IsSFiniteKernel J] (p : A) {f : X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂averaged G J p = ∫⁻ w, ∫⁻ x, f x ∂J (w,p) ∂G := by
  have h : Measurable fun q : W × A => ∫⁻ x, f x ∂J q := hf.lintegral_kernel
  rw [averaged,Kernel.lintegral_comp _ _ _ hf,Kernel.prod_apply,Kernel.const_apply,Kernel.id_apply,lintegral_prod _ h.aemeasurable]
  refine lintegral_congr fun w => ?_
  exact lintegral_dirac' _ (h.comp measurable_prodMk_left)

/-- A common posterior of all experiments is a posterior for the experiment with a random index. -/
theorem isPosterior_average {W : Type*} [MeasurableSpace W] (G : Measure W) [IsProbabilityMeasure G]
    (J : Kernel (W × A) X) [IsMarkovKernel J]
      (h : ∀ᵐ w ∂G, IsPosterior π (J.comap (fun p => (w,p)) measurable_prodMk_left) Q) :
    IsPosterior π (averaged G J) Q := by
  refine isPosterior_iff.mpr fun F hF => ?_
  have m₁ : Measurable fun q : W × A => ∫⁻ x, F (x,q.2) ∂J q := by
    have h : Measurable fun z : (W × A) × X => F (z.2,z.1.2) := hF.comp (measurable_snd.prodMk measurable_fst.snd)
    exact h.lintegral_kernel_prod_right'
  have m₂ : Measurable fun x => ∫⁻ q, F (x,q) ∂Q x := hF.lintegral_kernel_prod_right'
  have m₃ : Measurable fun q : W × A => ∫⁻ x, ∫⁻ q, F (x,q) ∂Q x ∂J q := m₂.lintegral_kernel
  have h₁ (p : A) := lintegral_averaged G J p (f := fun x => F (x,p)) (hF.comp measurable_prodMk_right)
  have h₂ (p : A) := lintegral_averaged G J p m₂
  simp_rw [h₁,h₂]
  have s₁ := lintegral_lintegral_swap (μ := π) (ν := G) (f := fun p w => ∫⁻ x, F (x,p) ∂J (w,p)) (m₁.comp measurable_swap).aemeasurable
  have s₂ := lintegral_lintegral_swap (μ := π) (ν := G) (f := fun p w => ∫⁻ x, ∫⁻ q, F (x,q) ∂Q x ∂J (w,p)) (m₃.comp measurable_swap).aemeasurable
  rw [s₁,s₂]
  exact lintegral_congr_ae (h.mono fun w hw => isPosterior_iff.mp hw F hF)

/-- The experiment in which a function φ of the index is observed together with the data. -/
def observed {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {φ : W → V} (hφ : Measurable φ) (J : Kernel (W × A) X) : Kernel (W × A) (V × X) := Kernel.deterministic (fun q : W × A => φ q.1) (hφ.comp measurable_fst) ×ₖ J

instance {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {φ : W → V} (hφ : Measurable φ) (J : Kernel (W × A) X) [IsMarkovKernel J] : IsMarkovKernel (observed hφ J) := by unfold observed; infer_instance

theorem lintegral_observed {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {φ : W → V} (hφ : Measurable φ) (J : Kernel (W × A) X) [IsSFiniteKernel J] (q : W × A) {f : V × X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂observed hφ J q = ∫⁻ x, f (φ q.1,x) ∂J q := by
  rw [observed,Kernel.prod_apply,Kernel.deterministic_apply,lintegral_prod _ hf.aemeasurable]
  exact lintegral_dirac' _ hf.lintegral_prod_right'

/-- If the posterior for a given index depends on the index only through φ, then it is the posterior for a random index of which φ is observed. -/
theorem isPosterior_average_observed {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {φ : W → V} (hφ : Measurable φ) (G : Measure W) [IsProbabilityMeasure G] (J : Kernel (W × A) X)
      [IsMarkovKernel J] {R : Kernel (V × X) A} [IsSFiniteKernel R]
    (h : ∀ᵐ w ∂G, IsPosterior π (J.comap (fun p => (w,p)) measurable_prodMk_left) (R.comap (fun x => (φ w,x)) measurable_prodMk_left)) : IsPosterior π (averaged G (observed hφ J)) R := by
  refine isPosterior_average G (observed hφ J)
      (h.mono fun w hw => isPosterior_iff.mpr fun F hF => ?_)
  have hF' : Measurable fun q : X × A => F ((φ w,q.1),q.2) := hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h₁ := isPosterior_iff.mp hw _ hF'
  have h₂ (p : A) := lintegral_observed hφ J (w,p) (f := fun y => F (y,p)) (hF.comp measurable_prodMk_right)
  have h₃ (p : A) := lintegral_observed hφ J (w,p) (f := fun y => ∫⁻ q, F (y,q) ∂R y) hF.lintegral_kernel_prod_right'
  simp only [Kernel.comap_apply] at h₁ ⊢
  simp only [h₂,h₃]
  exact h₁

/-- A posterior can be checked on countably many events that cover the sample space. On each event another experiment with the same posterior can be used. -/
theorem isPosterior_localize {I : Type*} [Countable I] {E : I → Set X}
    (hE : ∀ i, MeasurableSet (E i)) (hU : ⋃ i, E i = univ) (J : I → Kernel A X)
      [∀ i, IsSFiniteKernel (J i)]
        (hJ : ∀ i, ∀ᵐ p ∂π, (K p).restrict (E i) = (J i p).restrict (E i))
          (h : ∀ i, IsPosterior π (J i) Q) : IsPosterior π K Q := by
  have hs (i : I) : MeasurableSet (Prod.fst ⁻¹' E i : Set (X × A)) := measurable_fst (hE i)
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun i => (Prod.fst ⁻¹' E i : Set (X × A))) (by rw [← preimage_iUnion,hU,preimage_univ])).mpr fun i => ?_
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable ((Prod.fst ⁻¹' E i : Set (X × A)).indicator F) := hF.indicator (hs i)
  have h₁ {f : X → ℝ≥0∞} (p : A) (hp : (K p).restrict (E i) = (J i p).restrict (E i)) : ∫⁻ x, (E i).indicator f x ∂K p = ∫⁻ x, (E i).indicator f x ∂J i p := by
    rw [lintegral_indicator (hE i),lintegral_indicator (hE i),hp]
  have h₂ (x : X) (q : A) : (Prod.fst ⁻¹' E i : Set (X × A)).indicator F (x,q) = (E i).indicator (fun x => F (x,q)) x := rfl
  have h₃ (x : X) : ∫⁻ q, (Prod.fst ⁻¹' E i : Set (X × A)).indicator F (x,q) ∂Q x = (E i).indicator (fun x => ∫⁻ q, F (x,q) ∂Q x) x := by
    by_cases hx : x ∈ E i
    · simp only [h₂,indicator_of_mem hx]
    · simp only [h₂,indicator_of_notMem hx,lintegral_zero]
  have h₄ := isPosterior_iff.mp (h i) _ hF'
  have m : Measurable fun q : A × X => (Prod.fst ⁻¹' E i : Set (X × A)).indicator F q.swap := hF'.comp measurable_swap
  rw [← lintegral_indicator (hs i),← lintegral_indicator (hs i),Measure.lintegral_compProd hF',Measure.lintegral_bind K.aemeasurable hF'.lintegral_kernel_prod_right'.aemeasurable,lintegral_map hF' measurable_swap,Measure.lintegral_compProd m]
  simp_rw [h₃] at h₄ ⊢
  refine Eq.trans (lintegral_congr_ae ((hJ i).mono fun p hp => h₁ p hp)) (h₄.symm.trans ?_)
  exact lintegral_congr_ae ((hJ i).mono fun p hp => (h₁ (f := fun x => F (x,p)) p hp).symm)

end NonparametricBayes.PosteriorTransfer
