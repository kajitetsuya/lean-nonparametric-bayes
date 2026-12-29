/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.PredictiveDomain
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Selecting a joint density for a dominated finite kernel
GV (2017), §1.3, pp. 5–8. Start with the caller's σ-finite reference
measure. An equivalent finite measure is used internally, including
when the reference itself is zero.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {K : Kernel Θ X} [IsFiniteKernel K] {ν : Measure X} [SigmaFinite ν]

/-- One jointly measurable density works at every law dominated by ν.
No domination premise is imposed at other parameters. -/
theorem exists_joint_density (K : Kernel Θ X) [IsFiniteKernel K] (ν : Measure X)
    [SigmaFinite ν] :
    ∃ w : X → Θ → ℝ≥0∞, Measurable (Function.uncurry w) ∧
      ∀ θ, K θ ≪ ν → K θ = ν.withDensity (fun x => w x θ) := by
  let g := K.rnDeriv (Kernel.const Θ ν.toFinite)
  have hg : Measurable (Function.uncurry g) := K.measurable_rnDeriv _
  let f := ν.toFinite.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  refine ⟨fun x θ => f x * g θ x, (hf.comp measurable_fst).mul (hg.comp measurable_swap), ?_⟩
  intro θ hθ
  have he : g θ =ᵐ[ν.toFinite] (K θ).rnDeriv ν.toFinite :=
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := Kernel.const Θ ν.toFinite) (a := θ)
  change K θ = ν.withDensity (f * g θ)
  rw [withDensity_mul ν hf (show Measurable (g θ) from hg.comp (measurable_const.prodMk measurable_id))]
  unfold f
  rw [Measure.withDensity_rnDeriv_eq _ _ (toFinite_absolutelyContinuous ν), withDensity_congr_ae he,
    Measure.withDensity_rnDeriv_eq _ _ (hθ.trans (absolutelyContinuous_toFinite ν))]

/-- A full-domain Bayes formula derived from domination on a prior-full
set. The version is supplied, and all events share one predictive-null
exceptional set. -/
theorem IsPosterior.bayes_of_dominated [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    {π : Measure Θ} [IsFiniteMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) (hd : ∀ᵐ θ ∂π, K θ ≪ ν) :
    ∃ w : X → Θ → ℝ≥0∞, Measurable (Function.uncurry w) ∧
      (∀ᵐ θ ∂π, K θ = ν.withDensity (fun x => w x θ)) ∧
      ∃ S : Set X, MeasurableSet S ∧ (K ∘ₘ π) Sᶜ = 0 ∧ ∀ x ∈ S,
        (∫⁻ θ, w x θ ∂π) ∈ Ioo 0 ∞ ∧ ∀ A, MeasurableSet A →
          R x A = (∫⁻ θ in A, w x θ ∂π) / (∫⁻ θ, w x θ ∂π) := by
  obtain ⟨w,hw,h⟩ := exists_joint_density K ν
  have he := hd.mono (fun θ hθ => h θ hθ)
  exact ⟨w,hw,he,hR.exists_bayes_domain hw he⟩

end NonparametricBayes
