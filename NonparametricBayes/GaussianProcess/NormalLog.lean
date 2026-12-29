/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Tactic.FieldSimp

/-! # The normal likelihood ratio as a centered quadratic
GV (2017), Lemma 2.7, pp. 20–21. Arguments v and w are variances.
The measure under the numerator has mean m and variance v.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace NonparametricBayes

def normalKL (m n : ℝ) (v w : ℝ≥0) : ℝ :=
  (m-n)^2/(2*w) + (log ((w:ℝ)/v) + v/(w:ℝ) - 1)/2

def normalVariance (m n : ℝ) (v w : ℝ≥0) : ℝ :=
  v * (m-n)^2/(w:ℝ)^2 + ((v:ℝ)-w)^2/(2*(w:ℝ)^2)

def quadraticNoise (a b v x : ℝ) := a*(x^2-v) + b*x

theorem log_gaussianPDFReal_eq_neg (m x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    log (gaussianPDFReal m v x) =
      -(log (2 * Real.pi) + log v)/2 - (x-m)^2/(2*v) := by
  have hp : 0 < (v:ℝ) := by positivity
  rw [gaussianPDFReal,Real.log_mul (by positivity) (exp_pos _).ne',Real.log_inv,
    Real.log_sqrt (by positivity),Real.log_mul (by positivity) hp.ne',Real.log_exp]
  ring

theorem log_gaussianPDFReal_eq_normalKL (m n x : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    log (gaussianPDFReal m v x / gaussianPDFReal n w x) =
      normalKL m n v w + quadraticNoise ((1/(w:ℝ)-1/(v:ℝ))/2) ((m-n)/w) v (x-m) := by
  have hp : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hq : (w:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hw
  rw [Real.log_div (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hw).ne',
    log_gaussianPDFReal_eq_neg _ _ hv,log_gaussianPDFReal_eq_neg _ _
      hw,normalKL,quadraticNoise,Real.log_div hq hp]
  field_simp
  ring

theorem absolutelyContinuous_gaussianReal (m n : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    gaussianReal m v ≪ gaussianReal n w :=
  (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hw)

theorem llr_gaussianReal_ae_eq_normalKL (m n : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    llr (gaussianReal m v) (gaussianReal n w) =ᵐ[gaussianReal m v]
      fun x => normalKL m n v w + quadraticNoise ((1/(w:ℝ)-1/(v:ℝ))/2) ((m-n)/w) v (x-m) := by
  have hp := gaussianReal_absolutelyContinuous m hv
  have hq := absolutelyContinuous_gaussianReal m n hv hw
  filter_upwards [hp.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume) hq),
    hp.ae_le (rnDeriv_gaussianReal m v),hp.ae_le (rnDeriv_gaussianReal n w)] with x he h1 h2
  have hu := congrArg ENNReal.toReal he
  simp only [Pi.mul_apply,ENNReal.toReal_mul,h1,h2,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at hu
  unfold llr
  rw [← log_gaussianPDFReal_eq_normalKL _ _ _ hv hw,
    (eq_div_iff (gaussianPDFReal_pos _ _ _ hw).ne').mpr hu]

end NonparametricBayes
