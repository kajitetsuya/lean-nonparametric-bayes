/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalScore
public import NonparametricBayes.Contraction.Product
public import NonparametricBayes.Testing.Cover

/-!
# Uniform tests against product Hellinger neighborhoods

GV (2017), Lemma D.2 and Proposition D.9, pp. 534 and 540.
The score is fixed by two centers and a reference measure before choosing
the alternative. The size and miss bounds can be traded by a threshold.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι Θ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P Q R M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)] [∀ i, IsProbabilityMeasure (R i)] [∀ i, SigmaFinite (M i)]

/-- Product bound for a common perturbation budget. -/
theorem comparison_product_le (hp : ∀ i, P i ≪ M i) (hq : ∀ i, Q i ≪ M i)
    (hr : ∀ i, R i ≪ M i) {b : ℝ}
    (hsep : b + ∑ i, (hellingerSq (P i) (R i)).toReal ≤
      (∑ i, (hellingerSq (P i) (Q i)).toReal) / 6) :
    (∫⁻ x, ∏ i, comparison (P i) (Q i) (M i) (x i) ∂Measure.pi R) ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  rw [lintegral_pi_prod (f := fun i => comparison (P i) (Q i) (M i))
    (fun i => measurable_comparison _ _ _)]
  apply (Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => comparison_mean_le_exp (hp i) (hq i) (hr i))).trans
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Given one product center Q, all alternatives in the same neighborhood
share one likelihood comparison. The radius is expressed as a sum of squared
Hellinger distances. The upper bound on the null error uses no perturbation. -/
theorem testable_product_ball (hp : ∀ i, P i ≪ M i) (hq : ∀ i, Q i ≪ M i)
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    (hK : ∀ θ ∈ A, K θ = Measure.pi (q θ))
    (hdom : ∀ θ ∈ A, ∀ i, q θ i ≪ M i)
    {b : ℝ} (hsep : b ≤ (∑ i, (hellingerSq (P i) (Q i)).toReal) / 6)
    (hball : ∀ θ ∈ A, b + ∑ i, (hellingerSq (Q i) (q θ i)).toReal ≤
      (∑ i, (hellingerSq (Q i) (P i)).toReal) / 6)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    Testable (Measure.pi P) K A (c⁻¹ * ENNReal.ofReal (Real.exp (-b)))
      (c * ENNReal.ofReal (Real.exp (-b))) := by
  classical
  let g := fun x : ∀ i, X i => ∏ i, comparison (P i) (Q i) (M i) (x i)
  let f := fun x : ∀ i, X i => ∏ i, comparison (Q i) (P i) (M i) (x i)
  have hgf (x) : g x * f x = 1 := by
    unfold g f
    rw [← Finset.prod_mul_distrib]
    simp only [comparison_swap, Finset.prod_const_one]
  let B := {x | c ≤ g x}
  have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
    (measurable_comparison _ _ _).comp (measurable_pi_apply i)
  have hB : MeasurableSet B := measurableSet_le measurable_const hg
  refine ⟨B.indicator 1, measurable_const.indicator hB, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ B <;> simp [hx]
  · rw [lintegral_indicator_one hB, ← ENNReal.div_eq_inv_mul]
    refine (meas_ge_le_lintegral_div hg.aemeasurable hc hct).trans
      (ENNReal.div_le_div_right (comparison_product_le hp hq hp ?_) c)
    have hz (i : ι) : hellingerSq (P i) (P i) = 0 := by
      exact le_antisymm ((hellingerSq_le_kl _ _).trans (InformationTheory.klDiv_self _).le) bot_le
    simpa only [hz, ENNReal.toReal_zero, Finset.sum_const_zero, add_zero] using hsep
  · intro θ hθ
    rw [hK θ hθ]
    calc
      _ ≤ ∫⁻ x, c * f x ∂Measure.pi (q θ) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · simp [hx]
        · rw [indicator_of_notMem hx, tsub_zero]
          exact (hgf x).ge.trans (mul_le_mul' (le_of_not_ge hx) le_rfl)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ hct]
        exact mul_le_mul' le_rfl (comparison_product_le hq hp (hdom θ hθ) (hball θ hθ))

end NonparametricBayes
