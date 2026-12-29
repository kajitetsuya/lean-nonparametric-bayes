/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RandomDesign

/-! # Hellinger comparison and the variance correction
GV (2017), Lemma 2.7(i) and (iii), p. 20. The conditional variance
alone is the total variance exactly when the squared design displacement
is almost surely constant.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {f g : X → ℝ} {v w : ℝ≥0}

theorem regression_variance_eq_iff (hf : Measurable f) (hg : Measurable g)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : Integrable (fun x => (f x-g x)^2) G)
    (h : FiniteKL (regressionLaw G hf v) (regressionLaw G hg w)) :
    centeredLogMoment (regressionLaw G hf v) (regressionLaw G hg w) 2 h =
      ENNReal.ofReal (designVariance v w (designError G f g)) ↔
        ∀ᵐ x ∂G, (f x-g x)^2 = designError G f g := by
  let r := fun x => ENNReal.ofReal ((((f x-g x)^2-designError G f g)/(2*w))^2)
  have hm : Measurable r := by unfold r; fun_prop
  have hu : 2*(w:ℝ) ≠ 0 := by positivity
  rw [regression_variance_eq hf hg hv hw hi h]
  constructor
  · intro he
    have hz : (∫⁻ x, r x ∂G) = 0 := by
      refine le_antisymm ?_ zero_le
      apply ENNReal.le_of_add_le_add_left
        (ENNReal.ofReal_ne_top (r := designVariance v w (designError G f g)))
      rw [add_zero]
      exact he.le
    filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with x hx
    have hh := ENNReal.ofReal_eq_zero.mp hx
    have hs := le_antisymm hh (sq_nonneg _)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hs)).resolve_right hu)
  intro he
  have hz : (∫⁻ x, r x ∂G) = 0 := by
    refine (lintegral_eq_zero_iff hm).mpr ?_
    filter_upwards [he] with x hx
    simp [r,hx]
  exact (congrArg (_ + ·) hz).trans (add_zero _)

theorem toReal_hellingerSq_le_designError (hf : Measurable f) (hg : Measurable g)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : Integrable (fun x => (f x-g x)^2) G) :
    (hellingerSq (regressionLaw G hf v) (regressionLaw G hg w)).toReal ≤
      (designError G f g + 4*(√(v:ℝ)-√(w:ℝ))^2) / (√(v:ℝ)+√(w:ℝ))^2 := by
  let a := 4*(√(v:ℝ)-√(w:ℝ))^2
  let b := (√(v:ℝ)+√(w:ℝ))^2
  let u := fun x => ((f x-g x)^2+a)/b
  have hu : Integrable u G := (hi.add (integrable_const a)).div_const _
  have hn : ∀ x, 0 ≤ u x := fun x => by unfold u a b; positivity
  have he : (∫ x, u x ∂G) = (designError G f g + a)/b := by
    unfold u designError
    rw [integral_div,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hh : hellingerSq (regressionLaw G hf v) (regressionLaw G hg w) ≤
      ENNReal.ofReal (∫ x, u x ∂G) := by
    unfold regressionLaw
    rw [hellingerSq_eq_lintegral_hellingerSq (K := normalKernel hf (measurable_const (a := v)))
      (L := normalKernel hg (measurable_const (a := w))) (G := G)
      (Eventually.of_forall (fun x => absolutelyContinuous_gaussianReal (f x) (g x) hv hw)),
      ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hn)]
    refine lintegral_mono fun x => ?_
    have ht := ENNReal.ofReal_le_ofReal (toReal_hellingerSq_le (f x) (g x) hv hw)
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _))] at ht
    exact ht
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (integral_nonneg hn),he] at h1
  exact h1

theorem sqrt_toReal_hellingerSq_le_sqrt_designError (hf : Measurable f) (hg : Measurable g)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : Integrable (fun x => (f x-g x)^2) G) :
    √(hellingerSq (regressionLaw G hf v) (regressionLaw G hg w)).toReal ≤
      √(designError G f g)/(√(v:ℝ)+√(w:ℝ)) +
      2*|√(v:ℝ)-√(w:ℝ)| / (√(v:ℝ)+√(w:ℝ)) := by
  have hn : 0 ≤ designError G f g := integral_nonneg fun _ => sq_nonneg _
  refine (Real.sqrt_le_sqrt (toReal_hellingerSq_le_designError hf hg hv hw hi)).trans ?_
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt hn,mul_pow,sq_abs]
  linarith [show 0 ≤ 2 * √(designError G f g) * (2*|√(v:ℝ)-√(w:ℝ)|) by positivity]

end NonparametricBayes
