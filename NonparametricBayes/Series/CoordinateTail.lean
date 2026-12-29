/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakShrinkage

/-! # Summing true-sampling posterior coordinate probabilities
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorems 1 and 3, PDF pp. 6–7 and 11. The low and high
coordinate sets may overlap. The prior and truth need no global
square-summability assumption for this specified product update.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw
  isProbabilityMeasure_productPrior isMarkovKernel_productUpdate isMarkovKernel_dataLaw

variable {I : Type*} [Countable I] {t g s : I → ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

def exceptions (J : Set I) (A : I → Set ℝ) := {f : I → ℝ | ∃ i ∈ J, f i ∈ A i}

theorem measurableSet_exceptions (J : Set I) {A : I → Set ℝ} (h : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (exceptions J A) := by
  simp only [exceptions,ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hi : i ∈ J
  · simp only [hi,true_and]
    exact measurable_pi_apply i (h i)
  simp [hi]

theorem lintegral_dataLaw_le_tsum_indicator (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (J : Set I) {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (v : I → ℝ≥0∞)
    (h : ∀ i ∈ J, (∫⁻ z, reverseLaw (M i) (t i) z (A i) ∂observe (t i) (g i)) ≤ v i) :
    (∫⁻ y, productUpdate M t y (exceptions J A) ∂dataLaw t g) ≤ ∑' i, J.indicator v i := by
  let F (i : I) (_ : ℝ) (u : ℝ) := if i ∈ J then (A i).indicator (1 : ℝ → ℝ≥0∞) u else 0
  have hm (i) : Measurable (Function.uncurry (F i)) := by
    by_cases h : i ∈ J
    · simp only [F,ite_eq_left h]
      exact (show Measurable ((A i).indicator (1 : ℝ → ℝ≥0∞)) from
        measurable_const.indicator (hA _)).comp measurable_snd
    simp only [F,ite_eq_right h]
    exact measurable_const
  refine lintegral_dataLaw_le_tsum (measurableSet_exceptions _ hA) F hm _ ?_ ?_
  · rintro y f ⟨i,hi,hf⟩
    exact le_trans (by simp [F,hi,hf]) (le_tsum (f := fun j => F j (y j) (f j)) i)
  intro i
  by_cases hi : i ∈ J
  · simp only [F,ite_eq_left hi,indicator_of_mem hi,lintegral_indicator_one (hA i)]
    exact h i hi
  simp [F,hi]

theorem lintegral_observe_le_noiseCost_add {t g a : ℝ} (M : Measure ℝ) [IsProbabilityMeasure M]
    (A : Set ℝ) (ha : 0 ≤ a) {D : ℝ≥0∞}
    (h : ∀ y ∈ good (t*g) a, reverseLaw M t y A ≤ D) :
    (∫⁻ y, reverseLaw M t y A ∂observe t g) ≤ noiseCost a + D := by
  rw [← lintegral_add_compl _ (measurableSet_good (t*g) a).compl,compl_compl]
  have aux (S : Set ℝ) (hs : MeasurableSet S) (u : ℝ≥0∞)
      (hh : ∀ y ∈ S, reverseLaw M t y A ≤ u) :
      (∫⁻ y in S, reverseLaw M t y A ∂observe t g) ≤ u*observe t g S := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs hh
  refine add_le_add ((aux _ (measurableSet_good _ _).compl 1 (fun _ _ => prob_le_one)).trans ?_)
    ((aux _ (measurableSet_good _ _) D h).trans ?_)
  · rw [one_mul];exact measure_observe_le_noiseCost _ _ ha
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

def highError (H : Measure ℝ) (A : ℝ) := 2 + (reserve H 1)⁻¹*ENNReal.ofReal A

theorem lintegral_dataLaw_le_highError {δ A : ℝ} (hd : 0 < δ) (hh : WeakTail H A) (J : Set I)
    (x v : I → ℝ) (hx : ∀ i ∈ J, 1 ≤ x i) (hv : ∀ i ∈ J, 0 < v i)
    (hs : ∀ i ∈ J, |s i| ≤ v i*(x i)^(-(2+3*δ)))
    (ht : ∀ i ∈ J, |t i*s i| ≤ 1) :
    (∫⁻ y, productUpdate (productPrior H s) t y
      (exceptions J (fun i => exceed (stretch δ*|g i|+v i))) ∂dataLaw t g) ≤
      highError H A * ∑' i, ENNReal.ofReal (weakPrice δ (x i)) := by
  refine le_trans (lintegral_dataLaw_le_tsum_indicator _ _ (fun _ => measurableSet_exceed _)
    (fun i => highError H A * ENNReal.ofReal (weakPrice δ (x i))) ?_) ?_
  · intro i hi
    refine (lintegral_observe_le_noiseCost_add (t := t i) (g := g i) (scaleLaw H (s i)) _
      (show 0 ≤ deviation δ (x i) from sqrt_nonneg _) (fun _ hy => measure_reverseLaw_exceed_le hd
      (hx i hi) (hv i hi) hh (hs i hi) (ht i hi) hy)).trans_eq ?_
    rw [noiseCost_eq hd (hx i hi),highError,add_mul,mul_assoc]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => by by_cases h : i ∈ J <;> simp [h]

end NonparametricBayes.HeavyTailedSeries
