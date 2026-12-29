/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TiltedRow

/-! # Two equivalent off-sieve integrands
GV (2017), Theorem 8.36, (8.47), and (8.50), p. 220.
The change of law works even for an infinite tilted mass.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {P Q μ : Measure X}

theorem tilted_mass_swap_eq {f g r : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hr : Measurable r) (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    (∫⁻ x, ENNReal.ofReal (g x / r x) ∂P) =
      ∫⁻ x, ENNReal.ofReal (f x / r x) ∂Q := by
  rw [hP,hQ,lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (g := fun x => ENNReal.ofReal (g x / r x)) (hg.div hr).ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal (g := fun x => ENNReal.ofReal (f x / r x)) (hf.div hr).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hf' x),← ENNReal.ofReal_mul (hg' x),
    ← mul_div_assoc,← mul_div_assoc,mul_comm (f x)]

theorem logComparator_iff {q : X → ℝ} (hm : Measurable q) {u : ℝ} :
    LogComparator P q u ↔
      (∀ᵐ x ∂P, 0 < q x) ∧ (∫ x, -Real.log (q x) ∂P) ≤ u ∧
        (∫⁻ x, ENNReal.ofReal (Real.log (q x)^2) ∂P) ≤ ENNReal.ofReal u := by
  constructor
  · rintro ⟨f,_,h1,h2,he⟩
    refine ⟨he.mono fun x hx => lt_of_lt_of_eq (Real.exp_pos _) hx.symm, ?_, ?_⟩
    · refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
      filter_upwards [he] with x hx
      simp [hx]
    · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h2
      filter_upwards [he] with x hx
      simp [hx]
  · rintro ⟨hp,h1,h2⟩
    refine ⟨_,hm.log.neg,h1,?_,?_⟩
    · simpa only [Pi.neg_apply,neg_sq] using h2
    filter_upwards [hp] with x hx
    simp [Real.exp_log hx]

end NonparametricBayes
