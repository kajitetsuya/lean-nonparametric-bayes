/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalScore
public import NonparametricBayes.Divergence.VariationHellinger
public import NonparametricBayes.Hellinger.HellingerBasic

/-! # Auxiliary probability densities for reciprocal Hellinger tests
GV (2017), Lemma D.2, pp. 534–535. Normalize the linear combination
of the two roots with coefficients two and one. Both orientations
then have the same normalizer, even when the laws coincide.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q M : Measure X}

def blendMass (P Q : Measure X) := 9 - 2 * (hellingerSq P Q).toReal

def blendDensity (P Q M : Measure X) (x : X) :=
  (2 * √(P.rnDeriv M x).toReal + √(Q.rnDeriv M x).toReal)^2 / blendMass P Q

theorem measurable_blendDensity (P Q M : Measure X) : Measurable (blendDensity P Q M) := by
  unfold blendDensity
  fun_prop

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem blendMass_pos (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 < blendMass P Q := by
  have ht := ENNReal.toReal_mono (by norm_num) (hellingerSq_le_two P Q)
  norm_num at ht
  unfold blendMass
  linarith

theorem blendDensity_nonneg (P Q M : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : X) : 0 ≤ blendDensity P Q M x :=
  div_nonneg (sq_nonneg _) (blendMass_pos P Q).le

theorem blendDensity_integral [SigmaFinite M] (hp : P ≪ M) (hq : Q ≪ M) :
    (∫ x, blendDensity P Q M x ∂M) = 1 := by
  let p := fun x => (P.rnDeriv M x).toReal
  let q := fun x => (Q.rnDeriv M x).toReal
  have hi : Integrable p M := Measure.integrable_toReal_rnDeriv
  have hj : Integrable q M := Measure.integrable_toReal_rnDeriv
  have hg := integrable_root_gap P Q M
  have hs : Integrable (fun x => 6*p x + 3*q x) M := (hi.const_mul _).add (hj.const_mul _)
  have he : (fun x => (2*√(p x)+√(q x))^2) =
      fun x => 6*p x + 3*q x - 2*(√(p x)-√(q x))^2 := by
    funext x
    have hp' : 0 ≤ p x := ENNReal.toReal_nonneg
    have hq' : 0 ≤ q x := ENNReal.toReal_nonneg
    nlinarith [Real.sq_sqrt hp',Real.sq_sqrt hq']
  change (∫ x, (2*√(p x)+√(q x))^2 / blendMass P Q ∂M) = 1
  rw [integral_div,div_eq_iff (blendMass_pos P Q).ne',one_mul,he]
  unfold p q at *
  rw [integral_sub hs (hg.const_mul 2),integral_add (hi.const_mul 6) (hj.const_mul 3),
    integral_const_mul,integral_const_mul,integral_const_mul,Measure.integral_toReal_rnDeriv hp,
    Measure.integral_toReal_rnDeriv hq,probReal_univ,probReal_univ,blendMass,
    toReal_hellingerSq_eq hp hq]
  ring

theorem lintegral_ofReal_blendDensity_eq_one [SigmaFinite M] (hp : P ≪ M) (hq : Q ≪ M) :
    (∫⁻ x, ENNReal.ofReal (blendDensity P Q M x) ∂M) = 1 := by
  have hi : Integrable (blendDensity P Q M) M := by
    by_contra hn
    have h := integral_undef hn
    rw [blendDensity_integral hp hq] at h
    norm_num at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (blendDensity_nonneg P Q M)),
    blendDensity_integral hp hq, ENNReal.ofReal_one]

end NonparametricBayes
