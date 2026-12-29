/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavyProduct

/-! # Multiplicative tests on a finite block of coordinates
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. A finite product calculation under
the joint law of the data and a posterior draw avoids any
assumption on a global likelihood or moments outside the block.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw isMarkovKernel_dataLaw
    isMarkovKernel_productUpdate

variable {I : Type*}

theorem lintegral_infinitePi_eq_prod_lintegral (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (G : I → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (G i)) (B : Finset I) :
    (∫⁻ f, ∏ i ∈ B, G i (f i) ∂Measure.infinitePi M) =
      ∏ i ∈ B, ∫⁻ x, G i x ∂M i := by
  let F := fun y : B → ℝ => ∏ i : B, G i (y i)
  have hf : Measurable F :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  have he (f : I → ℝ) : (∏ i ∈ B, G i (f i)) = F (B.restrict f) := by
    simp [F,Finset.univ_eq_attach]
  simp_rw [he]
  rw [lintegral_restrict_infinitePi M hf]
  unfold F
  rw [lintegral_pi_prod (P := fun i : B => M i) (f := fun i => G i) (fun i => hm i),
    Finset.univ_eq_attach,Finset.prod_attach B (fun i => ∫⁻ x, G i x ∂M i)]

theorem lintegral_dataLaw_eq (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (t g : I → ℝ) (G : I → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (G i)) (B : Finset I) :
    (∫⁻ y, ∫⁻ f, ∏ i ∈ B, G i (f i) ∂productUpdate M t y ∂dataLaw t g) =
      ∏ i ∈ B, ∫⁻ z, ∫⁻ x, G i x ∂reverseLaw (M i) (t i) z ∂observe (t i) (g i) := by
  have he (y : I → ℝ) :
      (∫⁻ f, ∏ i ∈ B, G i (f i) ∂productUpdate M t y) =
      ∏ i ∈ B, ∫⁻ x, G i x ∂reverseLaw (M i) (t i) (y i) :=
    lintegral_infinitePi_eq_prod_lintegral (fun i => reverseLaw (M i) (t i) (y i)) G hm B
  simp_rw [he]
  exact lintegral_infinitePi_eq_prod_lintegral (fun i => observe (t i) (g i))
    (fun i z => ∫⁻ x, G i x ∂reverseLaw (M i) (t i) z)
    (fun i => (hm i).lintegral_kernel) B

def damp (t g x : ℝ) := ENNReal.ofReal (exp (-((t*(x-g))^2)))

theorem damp_measurable (t g) : Measurable (damp t g) := by unfold damp;fun_prop

theorem prod_damp_eq (B : Finset I) (t : ℝ) (g f : I → ℝ) :
    (∏ i ∈ B, damp t (g i) (f i)) =
      ENNReal.ofReal (exp (-(t^2 * ∑ i ∈ B, (f i-g i)^2))) := by
  unfold damp
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← exp_sum,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  simp only [mul_pow]

theorem block_le [Countable I] (B : Finset I) (t : ℝ) (g : I → ℝ)
    (R : Measure (I → ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (exp (-(t^2*u))) * R {f | sequenceLoss g f ≤ ENNReal.ofReal u} ≤
      ∫⁻ f, ∏ i ∈ B, damp t (g i) (f i) ∂R := by
  let S := {f | sequenceLoss g f ≤ ENNReal.ofReal u}
  rw [← setLIntegral_const]
  refine le_trans (b := ∫⁻ f in S, ∏ i ∈ B, damp t (g i) (f i) ∂R) ?_
    (setLIntegral_le_lintegral _ _)
  have hm : Measurable (sequenceLoss g) := Measurable.tsum fun i => by fun_prop
  refine setLIntegral_mono' (measurableSet_le hm measurable_const) fun f hf => ?_
  have he := (sum_le_tsum (f := fun i => ENNReal.ofReal ((f i-g i)^2)) B).trans hf
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),ENNReal.ofReal_le_ofReal_iff hu] at he
  rw [prod_damp_eq]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))))

end NonparametricBayes.HeavyTailedSeries
