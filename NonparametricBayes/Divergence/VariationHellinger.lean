/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.QuadraticDiscriminant
public import NonparametricBayes.Divergence.VariationDensity
public import NonparametricBayes.Divergence.Affinity

/-! # Hellinger and full variation with an arbitrary common reference
GV (2017), Lemma B.1(i)–(ii), pp. 517–518. The sharp upper comparison
extends to unequal finite masses. Both supports may have singular parts.
-/
@[expose] public section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem root_gap_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y)^2 ≤ |x-y| := by
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hy
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg y)]

theorem variation_linear {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    2*t*|x-y| ≤ (√x - √y)^2 + t^2*(2*(x+y) - (√x-√y)^2) := by
  have he : |x-y| = |√x - √y| * (√x + √y) := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)), ← abs_mul,
      mul_comm (√x - √y), ← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  have hu : 2*(x+y) - (√x-√y)^2 = (√x+√y)^2 := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hs := sq_nonneg (|√x - √y| - t*(√x+√y))
  rw [sub_sq,sq_abs] at hs
  rw [he,hu]
  linarith

variable {X : Type*} [MeasurableSpace X] {P Q M : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite M]

theorem integrable_root_gap (P Q M : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite M] :
    Integrable (fun x => (√(P.rnDeriv M x).toReal - √(Q.rnDeriv M x).toReal)^2) M := by
  have hi : Integrable (fun x => (P.rnDeriv M x).toReal) M := Measure.integrable_toReal_rnDeriv
  have hj : Integrable (fun x => (Q.rnDeriv M x).toReal) M := Measure.integrable_toReal_rnDeriv
  refine Integrable.mono' (hi.sub hj).abs (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact root_gap_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem hellinger_real_reference (hp : P ≪ M) (hq : Q ≪ M) :
    (hellingerSq P Q).toReal =
      ∫ x, (√(P.rnDeriv M x).toReal - √(Q.rnDeriv M x).toReal)^2 ∂M := by
  rw [hellingerSq_reference hp hq, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_root_gap P Q M) (.of_forall fun x => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

theorem hellingerSq_le_etvDist (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hellingerSq P Q ≤ etvDist P Q := by
  let μ := P + Q
  have hp : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hi : Integrable (fun x => (P.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hj : Integrable (fun x => (Q.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have ha : Integrable (fun x => |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal|) μ :=
    (hi.sub hj).abs
  rw [← ofReal_tvDist, tvDist_density hp hq, ofReal_integral_eq_lintegral_ofReal ha
    (.of_forall fun _ => abs_nonneg _), hellingerSq_reference hp hq]
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (root_gap_le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem tvDist_linear (hp : P ≪ M) (hq : Q ≪ M) (t : ℝ) :
    2*t*tvDist P Q ≤ (hellingerSq P Q).toReal +
      t^2*(2*(P.real univ + Q.real univ) - (hellingerSq P Q).toReal) := by
  let p := fun x => (P.rnDeriv M x).toReal
  let q := fun x => (Q.rnDeriv M x).toReal
  let g := fun x => (√(p x) - √(q x))^2
  have hi : Integrable p M := Measure.integrable_toReal_rnDeriv
  have hj : Integrable q M := Measure.integrable_toReal_rnDeriv
  have hg : Integrable g M := integrable_root_gap P Q M
  have ht : Integrable (fun x => 2*(p x+q x) - g x) M :=
    ((hi.add hj).const_mul 2).sub hg
  have he : (∫ x, 2*t*|p x-q x| ∂M) ≤
      ∫ x, g x + t^2*(2*(p x+q x) - g x) ∂M :=
    integral_mono ((hi.sub hj).abs.const_mul _) (hg.add (ht.const_mul _))
      (fun _ => variation_linear ENNReal.toReal_nonneg ENNReal.toReal_nonneg _)
  rw [integral_const_mul,integral_add hg (ht.const_mul _),integral_const_mul,
    integral_sub (show Integrable (fun x => 2*(p x+q x)) M from (hi.add hj).const_mul _) hg,integral_const_mul,integral_add hi hj] at he
  unfold p q at he
  rw [Measure.integral_toReal_rnDeriv hp,Measure.integral_toReal_rnDeriv hq] at he
  rw [tvDist_density hp hq,hellinger_real_reference hp hq]
  exact he

/-- The unequal-mass result includes zero measures, without dividing by
the total mass of either law. -/
theorem tvDist_sq_le_hellinger_finite (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tvDist P Q ^ 2 ≤ (hellingerSq P Q).toReal *
      (2*(P.real univ + Q.real univ) - (hellingerSq P Q).toReal) := by
  have hp : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' _
  have he := discrim_le_zero (a := 2*(P.real univ + Q.real univ) - (hellingerSq P Q).toReal)
    (b := -2 * tvDist P Q) (c := (hellingerSq P Q).toReal) (fun x => by
      linarith [tvDist_linear hp hq x])
  unfold discrim at he
  linarith

/-- The exact quadratic variation bound, including singular pairs. -/
theorem tvDist_sq_le_hellinger (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ^ 2 ≤ (hellingerSq P Q).toReal * (4 - (hellingerSq P Q).toReal) := by
  have h := tvDist_sq_le_hellinger_finite P Q
  norm_num at h
  exact h

theorem tvDist_le_hellinger (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ √(hellingerSq P Q).toReal * √(4 - (hellingerSq P Q).toReal) ∧
    √(hellingerSq P Q).toReal * √(4 - (hellingerSq P Q).toReal) ≤
      2 * √(hellingerSq P Q).toReal := by
  constructor
  · rw [← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact (Real.le_sqrt tvDist_nonneg
      ((sq_nonneg _).trans (tvDist_sq_le_hellinger P Q))).mpr (tvDist_sq_le_hellinger P Q)
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by
    linarith [show 0 ≤ (hellingerSq P Q).toReal from ENNReal.toReal_nonneg]⟩)

end NonparametricBayes
