/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.QuadraticNoise
public import NonparametricBayes.Divergence.PriorMass

/-! # Exact information between univariate Gaussian laws
GV (2017), Lemma 2.7, pp. 20–21. An arbitrary centering constant is
allowed in the second-moment identity to support random designs.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace NonparametricBayes
open Hellinger

variable {v w : ℝ≥0}

theorem normal_mean_ratio (m n : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    Integrable (llr (gaussianReal m v) (gaussianReal n w)) (gaussianReal m v) ∧
    (∫ x, llr (gaussianReal m v) (gaussianReal n w) x ∂gaussianReal m v) =
      normalKL m n v w := by
  let a := (1/(w:ℝ)-1/(v:ℝ))/2
  let b := (m-n)/(w:ℝ)
  have hc := llr_gaussianReal_ae_eq_normalKL m n hv hw
  obtain ⟨hi,he⟩ :=
      integrable_gaussianReal_and_integral_gaussianReal_eq m v (f := quadraticNoise a b v)
    (by unfold quadraticNoise; fun_prop) (quadraticNoise_integrable a b v)
  rw [quadraticNoise_integral] at he
  refine ⟨((integrable_const (normalKL m n v w)).add hi).congr hc.symm,?_⟩
  rw [integral_congr_ae hc]
  change (∫ x, normalKL m n v w + quadraticNoise a b v (x-m) ∂gaussianReal m v) = _
  rw [integral_add (integrable_const _) hi,he,add_zero,integral_const,probReal_univ,one_smul]

theorem sq_eq_normalVariance (m n : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((m-n)/(w:ℝ))^2*v + 2*((1/(w:ℝ)-1/(v:ℝ))/2)^2*(v:ℝ)^2 = normalVariance m n v w := by
  have hp : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hq : (w:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hw
  unfold normalVariance
  field_simp

theorem normal_second_ratio (m n d : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    let g := fun x => (llr (gaussianReal m v) (gaussianReal n w) x - d)^2
    Integrable g (gaussianReal m v) ∧ (∫ x, g x ∂gaussianReal m v) =
      (normalKL m n v w - d)^2 + normalVariance m n v w := by
  intro g
  let a := (1/(w:ℝ)-1/(v:ℝ))/2
  let b := (m-n)/(w:ℝ)
  let z := normalKL m n v w - d
  let f := fun x => (z + quadraticNoise a b v x)^2
  have hf : Measurable f := by unfold f quadraticNoise; fun_prop
  have ht := quadraticNoise_second a b z v
  obtain ⟨hi,he⟩ := integrable_gaussianReal_and_integral_gaussianReal_eq m v hf ht.1
  have hc : g =ᵐ[gaussianReal m v] fun x => f (x-m) := by
    filter_upwards [llr_gaussianReal_ae_eq_normalKL m n hv hw] with x hx
    unfold g f z a b
    rw [hx]
    ring
  refine ⟨hi.congr hc.symm,(integral_congr_ae hc).trans (he.trans (ht.2.trans ?_))⟩
  rw [add_assoc]
  exact congrArg (z^2 + ·) (sq_eq_normalVariance m n hv hw)

/-- Measure-valued identities at both the KL and centered-variation levels. -/
theorem exists_toReal_kl_eq_normalKL (m n : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ h : FiniteKL (gaussianReal m v) (gaussianReal n w),
      (kl (gaussianReal m v) (gaussianReal n w)).toReal = normalKL m n v w ∧
      centeredLogMoment (gaussianReal m v) (gaussianReal n w) 2 h =
        ENNReal.ofReal (normalVariance m n v w) := by
  obtain ⟨hi,he⟩ := normal_mean_ratio m n hv hw
  have h : FiniteKL (gaussianReal m v) (gaussianReal n w) :=
    lt_top_iff_ne_top.mpr
      (InformationTheory.klDiv_ne_top_iff.mpr ⟨absolutelyContinuous_gaussianReal m n hv hw,hi⟩)
  have hk := (kl_toReal_eq_integral_llr _ _ h).trans he
  refine ⟨h,hk,?_⟩
  obtain ⟨hs,hv'⟩ := normal_second_ratio m n (normalKL m n v w) hv hw
  simp only [centeredLogMoment,hk,Real.rpow_two,sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hs (.of_forall fun _ => sq_nonneg _),hv']
  simp

end NonparametricBayes
