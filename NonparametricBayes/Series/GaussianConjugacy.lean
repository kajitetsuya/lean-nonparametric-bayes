/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RandomNormal

/-! # Gaussian conjugacy including a point-mass prior
GV (2017), Example 8.6, p. 195 and §9.5.4, Theorem 9.21, p. 257.
The mean, prior variance, and positive noise variance are free.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes

/-- The shrinkage factor `w / (w + v)` of the posterior mean. -/
def shrinkage (w v : ℝ≥0) : ℝ := w / ((w:ℝ)+v)

def shrinkVariance (w v : ℝ≥0) : ℝ≥0 := w*v/(w+v)

def shrinkMean (m : ℝ) (w v : ℝ≥0) (y : ℝ) : ℝ := m + shrinkage w v * (y-m)

/-- The normal sampling kernel with variance `v`, centered at the parameter. -/
def gaussianObservation (v : ℝ≥0) : Kernel ℝ ℝ :=
  normalKernel measurable_id (measurable_const (a := v))

/-- The conjugate posterior of a normal mean, with prior mean `m`, prior variance `w`, and noise
variance `v`. -/
def gaussianPosterior (m : ℝ) (w v : ℝ≥0) : Kernel ℝ ℝ :=
  normalKernel (show Measurable (shrinkMean m w v) by unfold shrinkMean;fun_prop)
    (measurable_const (a := shrinkVariance w v))

instance isMarkovKernel_gaussianObservation (v : ℝ≥0) : IsMarkovKernel (gaussianObservation v) := by
  unfold gaussianObservation
  infer_instance

instance isMarkovKernel_gaussianPosterior (m : ℝ) (w v : ℝ≥0) :
    IsMarkovKernel (gaussianPosterior m w v) := by
  unfold gaussianPosterior
  infer_instance

variable {v w : ℝ≥0}

theorem normal_square_completion_eq (m x y : ℝ) (hw : w ≠ 0) (hv : v ≠ 0) :
    (x-m)^2/(2*w) + (y-x)^2/(2*v) =
      (y-m)^2/(2*((w:ℝ)+v)) + (x-shrinkMean m w v y)^2/(2*(shrinkVariance w v:ℝ)) := by
  have hw' : (w:ℝ) ≠ 0 := by positivity
  have hv' : (v:ℝ) ≠ 0 := by positivity
  have hs : 0 < (w:ℝ)+v := by positivity
  unfold shrinkMean shrinkage shrinkVariance
  push_cast
  field_simp
  ring

theorem gaussianPDF_mul_gaussianPDF_eq_gaussianPDF (m x y : ℝ) (hw : w ≠ 0) (hv : v ≠ 0) :
    gaussianPDF m w x * gaussianPDF x v y =
      gaussianPDF m (w+v) y * gaussianPDF (shrinkMean m w v y) (shrinkVariance w v) x := by
  have h : shrinkVariance w v ≠ 0 := by unfold shrinkVariance;positivity
  have h' : w+v ≠ 0 := by positivity
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_pos _ _ _ hw).le,
    ← ENNReal.ofReal_mul (gaussianPDFReal_pos _ _ _ h').le]
  congr 1
  apply Real.log_injOn_pos (mul_pos (gaussianPDFReal_pos _ _ _ hw) (gaussianPDFReal_pos _ _ _ hv))
    (mul_pos (gaussianPDFReal_pos _ _ _ h') (gaussianPDFReal_pos _ _ _ h))
  rw [log_mul (gaussianPDFReal_pos _ _ _ hw).ne' (gaussianPDFReal_pos _ _ _ hv).ne',
    log_mul (gaussianPDFReal_pos _ _ _ h').ne' (gaussianPDFReal_pos _ _ _ h).ne',
    log_gaussianPDFReal_eq_neg _ _ hw,log_gaussianPDFReal_eq_neg _ _ hv,
    log_gaussianPDFReal_eq_neg _ _ h',log_gaussianPDFReal_eq_neg _ _ h]
  have hs : log (shrinkVariance w v : ℝ) = log w + log v - log ((w+v:ℝ≥0):ℝ) := by
    unfold shrinkVariance
    push_cast
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  rw [hs,NNReal.coe_add]
  linarith [normal_square_completion_eq m x y hw hv]

theorem compProd_gaussianReal_add_eq_map_swap (m : ℝ) (w : ℝ≥0) (hv : v ≠ 0) :
    gaussianReal m (w+v) ⊗ₘ gaussianPosterior m w v =
      (gaussianReal m w ⊗ₘ gaussianObservation v).map Prod.swap := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply measurable_swap (hs.prod ht),preimage_swap_prod,
    Measure.compProd_apply_prod hs ht,Measure.compProd_apply_prod ht hs]
  change (∫⁻ y in s, gaussianReal (shrinkMean m w v y) (shrinkVariance w v) t
    ∂gaussianReal m (w+v)) = ∫⁻ x in t, gaussianReal x v s ∂gaussianReal m w
  by_cases hw : w = 0
  · subst w
    simp only [shrinkMean,shrinkage,shrinkVariance,NNReal.coe_zero,zero_div,zero_mul,zero_add,
      add_zero,gaussianReal_zero_var]
    rw [← lintegral_indicator ht,lintegral_dirac,setLIntegral_const,Measure.dirac_apply]
    by_cases hm : m ∈ t <;> simp [hm]
  have h : shrinkVariance w v ≠ 0 := by unfold shrinkVariance;positivity
  have h' : w+v ≠ 0 := by positivity
  rw [gaussianReal_of_var_ne_zero _ h',gaussianReal_of_var_ne_zero _ hw,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      (g := fun y => gaussianReal (shrinkMean m w v y) (shrinkVariance w v) t)
      ((gaussianPosterior m w v).measurable_coe ht) hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      (g := fun x => gaussianReal x v s) ((gaussianObservation v).measurable_coe hs) ht]
  simp only [Pi.mul_apply,gaussianReal_apply _ h t,gaussianReal_apply _ hv s]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF m w z.1 * gaussianPDF z.1 v z.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      (measurable_uncurry_gaussianPDF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  simp_rw [← lintegral_const_mul _ (measurable_gaussianPDF _ _),
      ← gaussianPDF_mul_gaussianPDF_eq_gaussianPDF m _ _ hw hv]
  exact (lintegral_lintegral_swap hm.aemeasurable).symm

end NonparametricBayes
