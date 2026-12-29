/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy

/-! # Hellinger approximation via a signed intermediate
GV (2017), Lemma 9.11, pp. 243–244. Only the relative error on
the positive set is needed. On the zero set one must instead
control the mass of the approximation. The intermediate need
not have total integral one.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    {m : ℝ} {t e d : X → ℝ}

theorem IsUnitDensity.signed_approximation_le [SigmaFinite μ] (hp : IsUnitDensity μ p)
    (hq : IsUnitDensity μ q) (hm : 0 ≤ m) (he : Integrable e μ) (hd : Integrable d μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ e x ∧ |t x-m*q x| ≤ d x ∧
      (0 < p x → (p x-t x)^2 ≤ p x*e x) ∧
      (p x = 0 → m*q x ≤ e x+d x)) :
    hellingerSq (profileLaw μ p) (profileLaw μ q) ≤
      ENNReal.ofReal (4*((∫ x, e x ∂μ)+(∫ x, d x ∂μ))) := by
  rw [hp.hellingerSq_eq hq]
  apply ENNReal.ofReal_le_ofReal
  have hi := (he.add hd).const_mul (2:ℝ)
  have hl : (fun x => (√(p x)-√m*√(q x))^2) ≤ᵐ[μ] fun x => 2*(e x+d x) := by
    filter_upwards [hp.2.1,hq.2.1,h] with x hx hy hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
    rw [← sqrt_mul hm]
    rcases hx.eq_or_lt with ha | ha
    · rw [← ha,sqrt_zero,zero_sub,neg_sq,sq_sqrt (mul_nonneg hm hy)]
      linarith [h₄ ha.symm,abs_nonneg (t x-m*q x)]
    exact (signed_root_error_le hx (mul_nonneg hm hy) h₁ (h₃ ha)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) zero_le_two)
  have ht := integral_mono_ae (hp.scaled_identity hq √m).1 hi hl
  simp only [Pi.add_apply,integral_const_mul,integral_add he hd] at ht
  exact (hp.normalize_le hq √m).trans (by linarith)

theorem IsUnitDensity.signed_approximation_full_le [SigmaFinite μ] (hp : IsUnitDensity μ p)
    (hq : IsUnitDensity μ q) (hm : 0 ≤ m) (he : Integrable e μ) (hd : Integrable d μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ e x ∧ |t x-m*q x| ≤ d x ∧ (p x-t x)^2 ≤ p x*e x) :
    hellingerSq (profileLaw μ p) (profileLaw μ q) ≤
      ENNReal.ofReal (4*((∫ x, e x ∂μ)+(∫ x, d x ∂μ))) := by
  refine hp.signed_approximation_le (t := t) hq hm he hd ?_
  filter_upwards [h] with x hx
  obtain ⟨he',hd',ht⟩ := hx
  refine ⟨he',hd',fun _ => ht,?_⟩
  intro hp'
  have hz : t x = 0 := by rw [hp'] at ht;nlinarith
  linarith [(abs_le.mp hd').1]

end NonparametricBayes
