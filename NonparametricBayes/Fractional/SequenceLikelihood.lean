/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.ProductPowers
public import NonparametricBayes.Posterior.DominatedBayes

/-! # A single full-data likelihood for every posterior power
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (1), (7), and (8), PDF pp. 4–6. Relative to the
pure noise law, choose a common measurable density for the
sampling laws. On the same full set the normalized powers of that
density yield the product updates, simultaneously for 0 < ρ ≤ 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isMarkovKernel_dataLaw isMarkovKernel_productUpdate isMarkovKernel_array
    isMarkovKernel_directData
  isMarkovKernel_directUpdate isMarkovKernel_posterior

variable {I : Type*} [Countable I] [DecidableEq I] (M : I → Measure ℝ)
    [∀ i, IsProbabilityMeasure (M i)] (t : I → ℝ)

theorem exists_likelihood
    (hp : ∀ᵐ f ∂Measure.infinitePi M, energy t f ≠ ∞) :
    let μ := Measure.infinitePi M
    let N := dataLaw t 0
    ∃ w : (I → ℝ) → (I → ℝ) → ℝ≥0∞, Measurable (Function.uncurry w) ∧
      (∀ f, energy t f ≠ ∞ → dataLaw t f = N.withDensity (fun y => w y f)) ∧
      ∀ g, energy t g ≠ ∞ → ∀ᵐ y ∂dataLaw t g, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        valid μ (fun f => w y f ^ ρ) ∧
        weightedUpdate μ (fun f => w y f ^ ρ) μ = array M ρ t y := by
  intro μ N
  have hz : energy t 0 ≠ ∞ := by simp [energy]
  obtain ⟨w,hmeas,hd⟩ := exists_joint_density (dataLaw t) N
  have hc f (hf : energy t f ≠ ∞) :
      dataLaw t f = N.withDensity (fun y => w y f) := hd f (absolutelyContinuous_dataLaw _ hz hf)
  have he : ∀ᵐ f ∂μ, dataLaw t f = N.withDensity (fun y => w y f) :=
    hp.mono fun _ hf => hc _ hf
  refine ⟨w,hmeas,hc,fun g hg => ?_⟩
  have ha : dataLaw t g ≪ dataLaw t ∘ₘ μ := by
    apply absolutelyContinuous_bind_of_mass
    intro h
    obtain ⟨f,hf,hf'⟩ := (hp.and (measure_eq_zero_iff_ae_notMem.mp h)).exists
    exact hf' (absolutelyContinuous_dataLaw _ hf hg)
  have hi :=
      (isPosterior_updateKernel hmeas he (Kernel.const _ μ)).ae_eq (isPosterior_infinitePi M t) ha
  filter_upwards [ha.ae_le (ae_predictive_evidence_good_mem_Ioo hmeas he),hi] with y hZ h
  intro ρ hr hu
  have hw : Measurable (w y) := hmeas.comp measurable_prodMk_left
  exact ⟨powered_valid hr hu hw hZ,weightedUpdate_eq_array M t y hw hZ hr hu h⟩

def Represents (M : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (n : ℕ) (g : ℕ → ℝ) :=
  ∃ w : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞, Measurable (Function.uncurry w) ∧
    (∀ᵐ f ∂Measure.infinitePi M, directData n f =
      (directData n 0).withDensity (fun y => w y f)) ∧
    ∀ᵐ y ∂directData n g, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      valid (Measure.infinitePi M) (fun f => w y f^ρ) ∧
      ∀ A, MeasurableSet A → posterior M ρ n y A =
        (∫⁻ f in A, w y f^ρ ∂Measure.infinitePi M)/(∫⁻ f, w y f^ρ ∂Measure.infinitePi M)

theorem represents_of_square {M : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    (hm : ∀ᵐ f ∂Measure.infinitePi M, seriesPower 2 f ≠ ∞)
    {g : ℕ → ℝ} (hg : seriesPower 2 g ≠ ∞) (n : ℕ) : Represents M n g := by
  let T := fun _ : ℕ => √(n:ℝ)
  have ht (i) : |T i| ≤ √(n:ℝ) := (abs_of_nonneg (sqrt_nonneg _)).le
  have he := hm.mono (fun _ h => energy_ne_top (by norm_num) le_rfl h ht)
  obtain ⟨w,hw,hd,hu⟩ := exists_likelihood M T he
  refine ⟨w,hw,he.mono fun _ h => hd _ h,?_⟩
  filter_upwards [hu g (energy_ne_top (by norm_num) le_rfl hg ht)] with y hy
  intro ρ hρ hr
  obtain ⟨hz,h⟩ := hy ρ hρ hr
  refine ⟨hz,fun A ha => ?_⟩
  exact (congrArg (fun Q : Measure (ℕ → ℝ) => Q A) h.symm).trans (weightedUpdate_apply hz ha)

end NonparametricBayes.TemperedPosterior
