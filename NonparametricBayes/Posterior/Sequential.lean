/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Posterior

/-! # Sequential disintegration without common densities
A composition rule for the Bayesian update of GV (2017), §1.3, pp. 5–8.
Conditional independence of two data blocks is encoded in their product
kernel. Neither block needs to be discrete or dominated.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R]

/-- Integrate a weighted posterior over a restricted observation event. -/
theorem IsPosterior.integrate_parameter_eq (h : IsPosterior π K R)
    {s : Set X} (hs : MeasurableSet s) {A : Set Θ} (hA : MeasurableSet A)
    {f : Θ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in s, ∫⁻ θ in A, f θ ∂R x ∂(K ∘ₘ π)) = ∫⁻ θ in A, K θ s * f θ ∂π := by
  have hm : Measurable (fun z : X × Θ => f z.2) := hf.comp measurable_snd
  rw [← Measure.setLIntegral_compProd hm hs hA, show (K ∘ₘ π) ⊗ₘ R = _ from h,
    setLIntegral_map (hs.prod hA) hm measurable_swap, preimage_swap_prod,
    Measure.setLIntegral_compProd (show Measurable (fun z : Θ × X => f z.swap.2) from
      hm.comp measurable_swap) hA hs]
  apply lintegral_congr
  intro θ
  simp [mul_comm]

variable {L : Kernel Θ Y} [IsMarkovKernel L]

/-- Generate the second block from the first via its posterior. -/
theorem IsPosterior.bind_prod_eq_compProd_bind (h : IsPosterior π K R) (L : Kernel Θ Y)
    [IsMarkovKernel L] :
    (K ×ₖ L) ∘ₘ π = (K ∘ₘ π) ⊗ₘ (L ∘ₖ R) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (K ×ₖ L).aemeasurable, Measure.compProd_apply_prod hs ht]
  simp only [Kernel.comp_apply' _ _ _ ht, Kernel.prod_apply_prod]
  simpa only [Measure.restrict_univ] using
    (h.integrate_parameter_eq hs MeasurableSet.univ (L.measurable_coe ht)).symm

/-- Composing two posterior versions gives a posterior for the joint data.
The second disintegration can fail on a first-stage predictive-null set. -/
theorem IsPosterior.sequential (h : IsPosterior π K R)
    {S : Kernel (X × Y) Θ} [IsMarkovKernel S]
    (hS : ∀ᵐ x ∂(K ∘ₘ π), IsPosterior (R x) L
      (S.comap (Prod.mk x) (measurable_const.prodMk measurable_id))) :
    IsPosterior π (K ×ₖ L) S := by
  unfold IsPosterior
  rw [h.bind_prod_eq_compProd_bind L]
  apply Measure.ext_prod₃_iff'.mpr
  intro s t A hs ht hA
  rw [Measure.compProd_apply_prod (hs.prod ht) hA,
    Measure.setLIntegral_compProd (S.measurable_coe hA) hs ht,
    Measure.map_apply measurable_swap ((hs.prod ht).prod hA), preimage_swap_prod,
    Measure.compProd_apply_prod hA (hs.prod ht)]
  simp only [Kernel.prod_apply_prod]
  rw [← h.integrate_parameter_eq hs hA (L.measurable_coe ht)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hS] with x hx
  change (∫⁻ y in t, S.comap (Prod.mk x) (measurable_const.prodMk measurable_id) y A
    ∂(L ∘ₘ R x)) = _
  rw [← Measure.compProd_apply_prod ht hA, show (L ∘ₘ R x) ⊗ₘ _ = _ from hx,
    Measure.map_apply measurable_swap (ht.prod hA), preimage_swap_prod,
    Measure.compProd_apply_prod hA ht]

/-- Transport the observations by an invertible measurable change of coordinates. -/
theorem IsPosterior.reindex (h : IsPosterior π K R) (e : X ≃ᵐ Y)
    (he : ∀ θ, L θ = (K θ).map e) :
    IsPosterior π L (R.comap e.symm e.symm.measurable) := by
  have hm : L ∘ₘ π = (K ∘ₘ π).map e := by
    ext s hs
    rw [Measure.bind_apply hs L.aemeasurable, Measure.map_apply e.measurable hs,
      Measure.bind_apply (e.measurable hs) K.aemeasurable]
    exact lintegral_congr fun θ => by rw [he, Measure.map_apply e.measurable hs]
  unfold IsPosterior
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    preimage_swap_prod, Measure.compProd_apply_prod ht hs, hm,
    setLIntegral_map hs ((R.comap e.symm e.symm.measurable).measurable_coe ht) e.measurable]
  simp only [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply, he, Measure.map_apply e.measurable hs]
  rw [← Measure.compProd_apply_prod (e.measurable hs) ht, show (K ∘ₘ π) ⊗ₘ R = _ from h,
    Measure.map_apply measurable_swap ((e.measurable hs).prod ht), preimage_swap_prod,
    Measure.compProd_apply_prod ht (e.measurable hs)]

end NonparametricBayes
