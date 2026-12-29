/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScalarResolution

/-! # Products and posterior versions for arbitrary coefficient laws
Agapiou and Castillo, arXiv:2308.04916v3, Equations (13), (15), (16), PDF pp. 7–10.
No Gaussian prior is required. The truth may lie outside the support
of the prior, including in the truncated model.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open Hellinger
attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw
variable {I : Type*}

/-- The sampling kernel of independent unit normal observations with means `t i * f i`. -/
def dataLaw (t : I → ℝ) :=
  coordinateKernel (X := fun _ : I => ℝ) (Y := fun _ => ℝ) (fun i => observe (t i))

def productUpdate (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] (t : I → ℝ) :=
  coordinateKernel (X := fun _ : I => ℝ) (Y := fun _ => ℝ) (fun i => reverseLaw (M i) (t i))

theorem isMarkovKernel_dataLaw (t : I → ℝ) : IsMarkovKernel (dataLaw t) := by
  unfold dataLaw;infer_instance

theorem isMarkovKernel_productUpdate (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (t : I → ℝ) :
    IsMarkovKernel (productUpdate M t) := by unfold productUpdate;infer_instance

attribute [local instance] isMarkovKernel_dataLaw isMarkovKernel_productUpdate

variable (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] (t : I → ℝ)

theorem isPosterior_infinitePi :
    IsPosterior (Measure.infinitePi M) (dataLaw t) (productUpdate M t) :=
  coordinate_posterior (π := M) (K := fun i => observe (t i))
    (ν := fun i => observe (t i) ∘ₘ M i) (R := fun i => reverseLaw (M i) (t i))
    (fun _ => isPosterior_observe _ _)

def energy (t f : I → ℝ) := ∑' i, ENNReal.ofReal ((t i*f i)^2)

theorem absolutelyContinuous_dataLaw {f g : I → ℝ} (hf : energy t f ≠ ∞) (hg : energy t g ≠ ∞) :
    dataLaw t g ≪ dataLaw t f := by
  refine absolutelyContinuous_infinitePi_of_kl_sum (fun i => observe (t i) (g i))
      (fun i => observe (t i) (f i)) ?_
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
  unfold energy
  rw [← tsum_add]
  refine tsum_le_tsum fun i => ?_
  obtain ⟨hk,he,_⟩ := exists_toReal_kl_eq_normalKL (t i*g i) (t i*f i) one_ne_zero one_ne_zero
  rw [observe_apply,observe_apply,← ENNReal.ofReal_toReal hk.ne,he,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [normalKL,NNReal.coe_one,div_one,Real.log_one]
  nlinarith [sq_nonneg (t i*g i+t i*f i)]

theorem product_versions_ae_eq [Countable I] {R : Kernel (I → ℝ) (I → ℝ)} [IsMarkovKernel R]
    (hR : IsPosterior (Measure.infinitePi M) (dataLaw t) R)
    (hm : ∀ᵐ f ∂Measure.infinitePi M, energy t f ≠ ∞)
    {g : I → ℝ} (hg : energy t g ≠ ∞) :
    R =ᵐ[dataLaw t g] productUpdate M t := by
  refine hR.ae_eq (isPosterior_infinitePi M t) (absolutelyContinuous_bind_of_mass ?_)
  have he : ∀ᵐ f ∂Measure.infinitePi M, dataLaw t g ≪ dataLaw t f :=
    hm.mono fun _ h => absolutelyContinuous_dataLaw t h hg
  intro hz
  obtain ⟨f,hf,hh⟩ := (he.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hh hf

theorem lintegral_dataLaw_eq_lintegral_observe (g : I → ℝ) (i : I) {G : ℝ → ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry G)) :
    (∫⁻ y, ∫⁻ f, G (y i) (f i) ∂productUpdate M t y ∂dataLaw t g) =
      ∫⁻ z, ∫⁻ x, G z x ∂reverseLaw (M i) (t i) z ∂observe (t i) (g i) := by
  have he (y : I → ℝ) : (∫⁻ f, G (y i) (f i) ∂productUpdate M t y) =
      ∫⁻ x, G (y i) x ∂reverseLaw (M i) (t i) (y i) :=
    (measurePreserving_eval_infinitePi (fun j => reverseLaw (M j) (t j) (y j)) i).lintegral_comp
      (f := G (y i)) (hm.comp measurable_prodMk_left)
  simp_rw [he]
  have hx : Measurable (fun z => ∫⁻ x, G z x ∂reverseLaw (M i) (t i) z) :=
    hm.lintegral_kernel_prod_right (κ := reverseLaw (M i) (t i))
  exact (measurePreserving_eval_infinitePi (fun j => observe (t j) (g j)) i).lintegral_comp hx

end NonparametricBayes.HeavyTailedSeries
