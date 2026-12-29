/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CoverageFailure

/-! # Power priors between the two thresholds
The example with exponent 3/4 belongs to the full open interval between 1/2 and 1. Each positive row uses the usual scalar Gaussian posterior of GV (2017), p. 383.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology

/-- The prior variance `n ^ (-r)`. -/
def priorVar (r : ℝ) (n : ℕ) : ℝ≥0 := ⟨(n:ℝ)^(-r),by positivity⟩

/-- The noise variance `1 / n`. -/
def noiseVar (n : ℕ) : ℝ≥0 := (n:ℝ≥0)⁻¹

theorem priorVar_pos (r : ℝ) {n : ℕ} (hn : 0 < n) : 0 < priorVar r n :=
  show (0:ℝ) < (n:ℝ)^(-r) by positivity

theorem noiseVar_pos {n : ℕ} (hn : 0 < n) : 0 < noiseVar n := by
  unfold noiseVar;positivity

theorem tendsto_noiseVar : Tendsto (fun n => (noiseVar n:ℝ)) atTop (𝓝 0) := by
  simpa [noiseVar] using! tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_noiseVar_div_priorVar {r : ℝ} (hr : r < 1) :
    Tendsto (fun n => (noiseVar n:ℝ)/priorVar r n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  simp only [Function.comp_apply,show (priorVar r n:ℝ) = (n:ℝ)^(-r) from rfl,noiseVar,NNReal.coe_inv,NNReal.coe_natCast]
  rw [show -(1-r) = -1-(-r) by ring,rpow_sub hp,rpow_neg hp.le,rpow_one]

theorem factor_eq_rpow (r : ℝ) {n : ℕ} (hn : 0 < n) :
    factor (priorVar r n) (noiseVar n) = (n:ℝ)^(r-1/2) := by
  have hp : 0 < (n:ℝ) := by positivity
  simp only [factor,show (priorVar r n:ℝ) = (n:ℝ)^(-r) from rfl,noiseVar,NNReal.coe_inv,NNReal.coe_natCast]
  rw [sqrt_eq_rpow,inv_rpow hp.le,rpow_neg hp.le,rpow_sub hp,div_inv_eq_mul]
  ring

theorem tendsto_factor {r : ℝ} (hr : 1/2 < r) :
    Tendsto (fun n => factor (priorVar r n) (noiseVar n)) atTop atTop := by
  refine ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (factor_eq_rpow r hn).symm

end NonparametricBayes.CredibleInterval
