/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.SignedRoot
public import NonparametricBayes.Hellinger.HellingerBasic

/-! # Hellinger energy after normalization
GV (2017), Lemma 9.11, pp. 243–244. A nonnegative approximation
of arbitrary mass can be normalized at a loss of at most a factor
two in squared Hellinger error. Both profiles may have zeros.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}

/-- The function `p` is a probability density relative to `μ`. -/
def IsUnitDensity (μ : Measure X) (p : X → ℝ) : Prop :=
  Measurable p ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧ Integrable p μ ∧ (∫ x, p x ∂μ) = 1

/-- The measure with density `p` relative to `μ`. -/
def profileLaw (μ : Measure X) (p : X → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (p x))

theorem IsUnitDensity.isProbabilityMeasure_profileLaw (h : IsUnitDensity μ p) :
    IsProbabilityMeasure (profileLaw μ p) := by
  constructor
  rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.2.2.1 h.2.1,h.2.2.2,ENNReal.ofReal_one]

theorem IsUnitDensity.root_integrable (hp : IsUnitDensity μ p) (hq : IsUnitDensity μ q) :
    Integrable (fun x => (√(p x)-√(q x))^2) μ := by
  apply (hp.2.2.1.add hq.2.2.1).mono' ((hp.1.sqrt.sub hq.1.sqrt).pow_const 2).aestronglyMeasurable
  filter_upwards [hp.2.1,hq.2.1] with x hx hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sqrt_sub_sq_le_add hx hy

theorem IsUnitDensity.hellingerSq_eq [SigmaFinite μ] (hp : IsUnitDensity μ p)
    (hq : IsUnitDensity μ q) :
    hellingerSq (profileLaw μ p) (profileLaw μ q) =
      ENNReal.ofReal (∫ x, (√(p x)-√(q x))^2 ∂μ) := by
  have hi := hp.isProbabilityMeasure_profileLaw
  have hj := hq.isProbabilityMeasure_profileLaw
  have ha : profileLaw μ p ≪ μ := withDensity_absolutelyContinuous _ _
  have hb : profileLaw μ q ≪ μ := withDensity_absolutelyContinuous _ _
  rw [hellingerSq_reference ha hb,ofReal_integral_eq_lintegral_ofReal
    (hp.root_integrable hq) (ae_of_all _ fun _ => sq_nonneg _)]
  unfold profileLaw
  refine lintegral_congr_ae ?_
  filter_upwards [hp.2.1,hq.2.1,Measure.rnDeriv_withDensity μ hp.1.ennreal_ofReal,
    Measure.rnDeriv_withDensity μ hq.1.ennreal_ofReal] with x hx hy he hf
  rw [he,hf,ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal hy]

theorem IsUnitDensity.scaled_identity (hp : IsUnitDensity μ p)
    (hq : IsUnitDensity μ q) (s : ℝ) :
    Integrable (fun x => (√(p x)-s*√(q x))^2) μ ∧
    (∫ x, (√(p x)-s*√(q x))^2 ∂μ) =
      (1-s)^2+s*(∫ x, (√(p x)-√(q x))^2 ∂μ) := by
  have hi := hp.2.2.1.const_mul (1-s)
  have hj := hq.2.2.1.const_mul (s*(s-1))
  have hk := (hp.root_integrable hq).const_mul s
  have he : (fun x => (√(p x)-s*√(q x))^2) =ᵐ[μ]
      fun x => (1-s)*p x+s*(s-1)*q x+s*(√(p x)-√(q x))^2 := by
    filter_upwards [hp.2.1,hq.2.1] with x hx hy
    exact scaled_root_eq_one hx hy s
  refine ⟨((hi.add hj).add hk).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (show Integrable (fun x => (1-s)*p x+s*(s-1)*q x) μ from hi.add hj) hk,integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul,hp.2.2.2,hq.2.2.2]
  ring

theorem IsUnitDensity.normalize_le (hp : IsUnitDensity μ p) (hq : IsUnitDensity μ q)
    (s : ℝ) :
    (∫ x, (√(p x)-√(q x))^2 ∂μ) ≤ 2*(∫ x, (√(p x)-s*√(q x))^2 ∂μ) := by
  rw [(hp.scaled_identity hq s).2]
  refine normalization_factor_two_le (integral_nonneg fun _ => sq_nonneg _) ?_ _
  refine (integral_mono_ae (hp.root_integrable hq) (hp.2.2.1.add hq.2.2.1) ?_).trans ?_
  · filter_upwards [hp.2.1,hq.2.1] with x hx hy
    exact sqrt_sub_sq_le_add hx hy
  simp only [Pi.add_apply]
  rw [integral_add hp.2.2.1 hq.2.2.1,hp.2.2.2,hq.2.2.2]
  norm_num

end NonparametricBayes
