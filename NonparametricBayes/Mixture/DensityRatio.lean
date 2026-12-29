/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The mean of a likelihood ratio for close densities
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 1, PDF p. 6. If the squared difference of two densities is at most a small multiple of a weight times one of the densities, then the mean of the likelihood ratio is close to one. This is a bound for the chi-square divergence.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.DensityRatio

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} {p q h : X → ℝ}

/-- The measure with a real density. -/
def law (ρ : Measure X) (p : X → ℝ) : Measure X := ρ.withDensity fun x => ENNReal.ofReal (p x)

theorem law_eq (hp : Measurable p) (hq : Measurable q) (h₀ : ∀ x, 0 < p x) : (law ρ p).withDensity (fun x => ENNReal.ofReal (q x/p x)) = law ρ q := by
  have h₁ : Measurable fun x => ENNReal.ofReal (q x/p x) := (hq.div hp).ennreal_ofReal
  unfold law
  rw [← withDensity_mul ρ hp.ennreal_ofReal h₁]
  congr 1
  funext x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (h₀ x).le,mul_div_cancel₀ _ (h₀ x).ne']

theorem absolutelyContinuous_law (hp : Measurable p) (hq : Measurable q) (h₀ : ∀ x, 0 < p x) :
    law ρ q ≪ law ρ p := by
  rw [← law_eq hp hq h₀]
  exact withDensity_absolutelyContinuous _ _

/-- The mean of the likelihood ratio as an integral. -/
theorem mean_eq [SigmaFinite ρ] (hp : Measurable p) (hq : Measurable q) (h₀ : ∀ x, 0 < p x) (h₁ : ∀ x, 0 ≤ q x) : ∫⁻ x, (law ρ q).rnDeriv (law ρ p) x ∂law ρ q = ∫⁻ x, ENNReal.ofReal (q x^2/p x) ∂ρ := by
  have : SigmaFinite (law ρ p) := by unfold law; infer_instance
  have h₂ : (law ρ q).rnDeriv (law ρ p) =ᵐ[law ρ p] fun x => ENNReal.ofReal (q x/p x) := by
    conv_lhs => rw [← law_eq hp hq h₀]
    exact Measure.rnDeriv_withDensity _ (hq.div hp).ennreal_ofReal
  rw [lintegral_congr_ae ((absolutelyContinuous_law hp hq h₀).ae_le h₂)]
  have h₃ : Measurable fun x => ENNReal.ofReal (q x/p x) := (hq.div hp).ennreal_ofReal
  unfold law
  rw [lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal h₃]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (h₁ x)]
  congr 1
  ring

/-- **The mean of the likelihood ratio of two close densities.** -/
theorem mean_le [SigmaFinite ρ] (hp : Measurable p) (hq : Measurable q) (h₀ : ∀ x, 0 < p x) (h₁ : ∀ x, 0 ≤ q x) (ip : Integrable p ρ) (iq : Integrable q ρ) (ep : ∫ x, p x ∂ρ = 1) (eq : ∫ x, q x ∂ρ = 1)
    (ih : Integrable h ρ) {s : ℝ} (hs : ∀ x, (q x-p x)^2 ≤ s*h x*p x) : ∫⁻ x, (law ρ q).rnDeriv (law ρ p) x ∂law ρ q ≤ ENNReal.ofReal (1+s*∫ x, h x ∂ρ) := by
  rw [mean_eq hp hq h₀ h₁]
  have h₂ (x : X) : q x^2/p x ≤ p x+2*(q x-p x)+s*h x := by
    rw [div_le_iff₀ (h₀ x)]
    nlinarith [hs x]
  have i₁ : Integrable (fun x => 2*(q x-p x)) ρ := (iq.sub ip).const_mul 2
  have i₂ : Integrable (fun x => p x+2*(q x-p x)) ρ := ip.add i₁
  have i₃ : Integrable (fun x => p x+2*(q x-p x)+s*h x) ρ := i₂.add (ih.const_mul s)
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h₂ x)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i₃ (ae_of_all _ fun x => (div_nonneg (sq_nonneg _) (h₀ x).le).trans (h₂ x)),integral_add i₂ (ih.const_mul s),integral_add ip i₁,integral_const_mul,integral_const_mul,integral_sub iq ip,ep,eq]
  norm_num

end NonparametricBayes.DensityRatio
end
