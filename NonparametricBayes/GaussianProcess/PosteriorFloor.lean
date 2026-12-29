/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Disintegration
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Persistent posterior mass under a local comparison of laws
GV (2017), Theorem 11.23, p. 323. If on an observation event
the laws within a parameter region dominate all competitors,
posterior mass there cannot be arbitrarily small. Nuisance
parameters need only be compared at the same nuisance value.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

section
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R] {A : Set Θ} {G : Set X}

theorem IsPosterior.ae_le_apply_of_local_floor (h : IsPosterior π K R) (hA : MeasurableSet A)
    (hG : MeasurableSet G) {c : ℝ≥0∞}
    (hm : ∀ D, MeasurableSet D → D ⊆ G → c * (K ∘ₘ π) D ≤ (K ∘ₘ π.restrict A) D) :
    ∀ᵐ x ∂(K ∘ₘ π), x ∈ G → c ≤ R x A := by
  rw [← ae_restrict_iff' hG]
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (f := fun _ => c) (g := fun x => R x A) measurable_const ?_
  intro D hD _
  have hu := hm (D ∩ G) (hD.inter hG) inter_subset_right
  rw [← h.restrict_prior_eq hA,withDensity_apply _ (hD.inter hG)] at hu
  rw [Measure.restrict_restrict hD,setLIntegral_const]
  exact hu

theorem IsPosterior.local_floor_transfer_le (h : IsPosterior π K R)
    {P : Measure X} (hp : P ≪ K ∘ₘ π) (hA : MeasurableSet A)
    (hG : MeasurableSet G) {c : ℝ≥0∞}
    (hm : ∀ D, MeasurableSet D → D ⊆ G → c * (K ∘ₘ π) D ≤ (K ∘ₘ π.restrict A) D) :
    P G ≤ P {x | c ≤ R x A} :=
  measure_mono_ae (hp.ae_le (h.ae_le_apply_of_local_floor hA hG hm))

end

variable {X Θ V : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace V]
    {γ : Measure Θ} [IsProbabilityMeasure γ] {ν : Measure V} [IsFiniteMeasure ν]
    {K : Kernel (Θ × V) X} [IsMarkovKernel K] {R : Kernel X (Θ × V)} [IsMarkovKernel R]
    {A : Set Θ} {G : Set X} {c : ℝ≥0∞}

omit [IsMarkovKernel K] in
theorem predictive_product_le (hA : MeasurableSet A)
    (h : ∀ᵐ v ∂ν, ∀ z ∈ A, ∀ y, ∀ D, MeasurableSet D → D ⊆ G →
      c * K (y,v) D ≤ K (z,v) D)
    (D : Set X) (hD : MeasurableSet D) (hd : D ⊆ G) :
    (c * γ A) * (K ∘ₘ γ.prod ν) D ≤ (K ∘ₘ (γ.prod ν).restrict (A ×ˢ univ)) D := by
  rw [← Measure.restrict_prod_eq_prod_univ,Measure.bind_apply hD K.aemeasurable,
    Measure.bind_apply hD K.aemeasurable,lintegral_prod_symm _ (K.measurable_coe hD).aemeasurable,
    lintegral_prod_symm _ (K.measurable_coe hD).aemeasurable]
  have hm : Measurable (fun v => ∫⁻ y, K (y,v) D ∂γ) :=
    (K.measurable_coe hD).lintegral_prod_left'
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with v hv
  rw [mul_right_comm,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  rw [← lintegral_const_mul _ (show Measurable (fun y => K (y,v) D) from
    (K.measurable_coe hD).comp measurable_prodMk_right)]
  exact (lintegral_mono fun y => hv z hz y D hD hd).trans (by simp)

theorem IsPosterior.product_floor_le (hR : IsPosterior (γ.prod ν) K R)
    {P : Measure X} (hp : P ≪ K ∘ₘ γ.prod ν)
    (hA : MeasurableSet A) (hG : MeasurableSet G)
    (h : ∀ᵐ v ∂ν, ∀ z ∈ A, ∀ y, ∀ D, MeasurableSet D → D ⊆ G →
      c * K (y,v) D ≤ K (z,v) D) :
    P G ≤ P {x | c * γ A ≤ R x (A ×ˢ univ)} :=
  hR.local_floor_transfer_le hp (hA.prod MeasurableSet.univ) hG
    (predictive_product_le hA h)

end NonparametricBayes
