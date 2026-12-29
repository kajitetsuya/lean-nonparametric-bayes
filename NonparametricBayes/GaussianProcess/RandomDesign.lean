/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RandomNormal

/-! # Random-design regression with unequal noise scales
GV (2017), Lemma 2.7, p. 20. The random conditional KL contributes
a second, between-design component to the total log-likelihood variance.
No fourth-moment assumption is needed for the extended formula.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {f g : X → ℝ} {v w : ℝ≥0}

/-- The joint law of a design point drawn from `G` and a normal response with mean `f` and
variance `v`. -/
def regressionLaw (G : Measure X) {f : X → ℝ} (hf : Measurable f) (v : ℝ≥0) :=
  G ⊗ₘ normalKernel hf (measurable_const (a := v))

instance isProbabilityMeasure_regressionLaw {f : X → ℝ} (hf : Measurable f) (v : ℝ≥0) :
    IsProbabilityMeasure (regressionLaw G hf v) := by unfold regressionLaw; infer_instance

/-- The integrated squared difference of two regression functions under the design law `G`. -/
def designError (G : Measure X) (f g : X → ℝ) := ∫ x, (f x - g x)^2 ∂G

theorem finiteKL_regressionLaw_and_toReal_kl_eq_designError (hf : Measurable f) (hg : Measurable g)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : Integrable (fun x => (f x-g x)^2) G) :
    FiniteKL (regressionLaw G hf v) (regressionLaw G hg w) ∧
    (kl (regressionLaw G hf v) (regressionLaw G hg w)).toReal =
      designError G f g/(2*w) + (Real.log ((w:ℝ)/v) + v/(w:ℝ) - 1)/2 := by
  have hk : Integrable (fun x => normalKL (f x) (g x) v w) G :=
    (hi.div_const _).add (integrable_const _)
  have hn : ∀ᵐ x ∂G, 0 ≤ normalKL (f x) (g x) v w := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨_,he,_⟩ := exists_toReal_kl_eq_normalKL (f x) (g x) hv hw
    rw [← he]
    exact ENNReal.toReal_nonneg
  have he : kl (regressionLaw G hf v) (regressionLaw G hg w) =
      ENNReal.ofReal (∫ x, normalKL (f x) (g x) v w ∂G) := by
    unfold regressionLaw
    rw [kl_eq hf hg measurable_const measurable_const
      (Eventually.of_forall fun _ => hv) (Eventually.of_forall fun _ => hw),
      ofReal_integral_eq_lintegral_ofReal hk hn]
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top,?_⟩
  rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  unfold normalKL designError
  rw [integral_add (hi.div_const _) (integrable_const _), integral_div,
    integral_const,probReal_univ,one_smul]

/-- Conditional variance at the mean squared design error. -/
def designVariance (v w : ℝ≥0) (s : ℝ) :=
  (v:ℝ)*s/(w:ℝ)^2 + ((v:ℝ)-w)^2/(2*(w:ℝ)^2)

theorem regression_variance_eq (hf : Measurable f) (hg : Measurable g)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : Integrable (fun x => (f x-g x)^2) G)
    (h : FiniteKL (regressionLaw G hf v) (regressionLaw G hg w)) :
    centeredLogMoment (regressionLaw G hf v) (regressionLaw G hg w) 2 h =
      ENNReal.ofReal (designVariance v w (designError G f g)) +
      ∫⁻ x, ENNReal.ofReal ((((f x-g x)^2-designError G f g)/(2*w))^2) ∂G := by
  let V := fun x => normalVariance (f x) (g x) v w
  have hV : Integrable V G := ((hi.const_mul (v:ℝ)).div_const _).add (integrable_const _)
  have hV' : Measurable V := by unfold V normalVariance; fun_prop
  have hmean : (∫ x, V x ∂G) = designVariance v w (designError G f g) := by
    unfold V normalVariance designVariance designError
    rw [integral_add ((hi.const_mul _).div_const _) (integrable_const _),
      integral_div,integral_const_mul,integral_const,probReal_univ,one_smul]
  have hn : ∀ᵐ x ∂G, 0 ≤ V x := Eventually.of_forall fun _ => normalVariance_nonneg _ _ _ _
  have hk := (finiteKL_regressionLaw_and_toReal_kl_eq_designError hf hg hv hw hi).2
  rw [← hmean,ofReal_integral_eq_lintegral_ofReal hV hn,← lintegral_add_left hV'.ennreal_ofReal]
  unfold regressionLaw at hk h ⊢
  rw [joint_normal_variance_eq hf hg measurable_const measurable_const
    (Eventually.of_forall fun _ => hv) (Eventually.of_forall fun _ => hw) h]
  refine lintegral_congr fun x => ?_
  rw [hk,normalKL,add_sub_add_right_eq_sub,← sub_div,add_comm,
    ENNReal.ofReal_add (normalVariance_nonneg _ _ _ _) (sq_nonneg _)]

end NonparametricBayes
