/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.AuxiliaryDensities

/-! # Root likelihood ratios of auxiliary densities
GV (2017), Lemma D.2, pp. 534–535. The value one on common zeros
keeps the two scores reciprocal under arbitrary perturbations.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q M : Measure X}

/-- Square-root likelihood ratio for a pair with identical zero sets. -/
def rootScore (p q : X → ℝ) (x : X) : ℝ≥0∞ :=
  if p x = 0 then 1 else ENNReal.ofReal (√(q x) / √(p x))

theorem blendDensity_eq_zero_iff (P Q M : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (x : X) : blendDensity P Q M x = 0 ↔
      (P.rnDeriv M x).toReal = 0 ∧ (Q.rnDeriv M x).toReal = 0 := by
  rw [blendDensity,div_eq_zero_iff]
  simp only [(blendMass_pos P Q).ne',or_false,sq_eq_zero_iff]
  constructor
  · intro h
    have hp := Real.sqrt_nonneg (P.rnDeriv M x).toReal
    have hq := Real.sqrt_nonneg (Q.rnDeriv M x).toReal
    have h1 : √(P.rnDeriv M x).toReal = 0 := by linarith
    have h2 : √(Q.rnDeriv M x).toReal = 0 := by linarith
    exact ⟨(Real.sqrt_eq_zero ENNReal.toReal_nonneg).mp h1,
      (Real.sqrt_eq_zero ENNReal.toReal_nonneg).mp h2⟩
  rintro ⟨hp,hq⟩
  simp [hp,hq]

theorem rootScore_eq_comparison (P Q M : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    rootScore (blendDensity P Q M) (blendDensity Q P M) = comparison P Q M := by
  funext x
  rw [rootScore]
  split_ifs with h
  · obtain ⟨hp,hq⟩ := (blendDensity_eq_zero_iff P Q M x).mp h
    simp [comparison,testScore,hp,hq]
  let a := √(P.rnDeriv M x).toReal
  let b := √(Q.rnDeriv M x).toReal
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ht : 0 < 2*a+b := by
    refine lt_of_le_of_ne (by positivity) fun he => h ?_
    change (2*a+b)^2 / blendMass P Q = 0
    rw [← he]
    simp
  have he : blendMass Q P = blendMass P Q := by
    rw [blendMass,blendMass,hellingerSq_symm]
  have hu := Real.sqrt_pos.mpr (blendMass_pos P Q)
  change ENNReal.ofReal (√((2*b+a)^2/blendMass Q P) / √((2*a+b)^2/blendMass P Q)) =
    ENNReal.ofReal (testScore a b)
  rw [he,Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ 2*b+a),Real.sqrt_sq ht.le,testScore_eq_add_two ht,
    add_comm a (2*b),div_div_div_cancel_right₀ hu.ne']

/-- Both densities are fixed before the perturbing law is quantified.
The conclusion is multiplied by six to keep all terms nonnegative. -/
theorem auxiliary_testing_pair [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [SigmaFinite M] (hp : P ≪ M) (hq : Q ≪ M) :
    ∃ p q : X → ℝ, Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x ∧ 0 ≤ q x) ∧
      (∀ x, p x = 0 ↔ q x = 0) ∧
      (∫⁻ x, ENNReal.ofReal (p x) ∂M) = 1 ∧ (∫⁻ x, ENNReal.ofReal (q x) ∂M) = 1 ∧
      ∀ R : Measure X, IsProbabilityMeasure R → R ≪ M →
        6 * (∫⁻ x, rootScore p q x ∂R) + 1 + hellingerSq P Q ≤
          6 * 1 + 1 + 6 * hellingerSq P R ∧
        6 * (∫⁻ x, rootScore q p x ∂R) + 1 + hellingerSq P Q ≤
          6 * 1 + 1 + 6 * hellingerSq Q R := by
  refine ⟨blendDensity P Q M,blendDensity Q P M,measurable_blendDensity _ _ _,
    measurable_blendDensity _ _ _,fun x => ⟨blendDensity_nonneg _ _ _ x,
      blendDensity_nonneg _ _ _ x⟩,fun x => ?_,lintegral_ofReal_blendDensity_eq_one hp hq,
    lintegral_ofReal_blendDensity_eq_one hq hp,?_⟩
  · rw [blendDensity_eq_zero_iff,blendDensity_eq_zero_iff,and_comm]
  intro R hR hr
  rw [rootScore_eq_comparison,rootScore_eq_comparison]
  refine ⟨lintegral_comparison_le hp hq hr,?_⟩
  rw [hellingerSq_symm P Q]
  exact lintegral_comparison_le hq hp hr

end NonparametricBayes
