/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ExactQuantile
public import NonparametricBayes.Series.SequenceRisk

/-! # Normal credible intervals and their diameter
Gaussian conjugacy as in GV (2017), pp. 257 and 383. The nominal probability and the sampling coverage are separate measures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology
variable {u v w : ℝ≥0}

def interval (m : ℝ) (v : ℝ≥0) (z : ℝ) := Icc (m-z*√(v:ℝ)) (m+z*√(v:ℝ))

def credible (w v : ℝ≥0) (z y : ℝ) :=
  interval (shrinkMean 0 w v y) (shrinkVariance w v) z

def covers (w v : ℝ≥0) (z t : ℝ) := {y | t ∈ credible w v z y}

theorem mem_interval_iff_abs_sub_le_sqrt (m : ℝ) (v : ℝ≥0) (z t : ℝ) :
    t ∈ interval m v z ↔ |t-m| ≤ z*√(v:ℝ) := by
  unfold interval
  rw [mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem measurableSet_covers (w v : ℝ≥0) (z t : ℝ) : MeasurableSet (covers w v z t) := by
  unfold covers credible
  simp only [mem_interval_iff_abs_sub_le_sqrt,shrinkMean]
  exact measurableSet_le (by fun_prop) measurable_const

theorem measurePreserving_add_sqrt_mul (m : ℝ) (v : ℝ≥0) : MeasurePreserving
    (fun z => m + √(v:ℝ)*z) (gaussianReal 0 1) (gaussianReal m v) := by
  refine ⟨by fun_prop,?_⟩
  rw [show (fun z => m + √(v:ℝ)*z) = (m+·) ∘ (√(v:ℝ)*·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul,gaussianReal_map_const_add,mul_zero,mul_one,zero_add]
  congr 1
  exact NNReal.eq (sq_sqrt v.coe_nonneg)

theorem measure_gaussianReal_interval_eq_nominal (m : ℝ) (hv : 0 < v) (z : ℝ) :
    gaussianReal m v (interval m v z) = nominal z := by
  have hp : 0 < √(v:ℝ) := by positivity
  rw [← (measurePreserving_add_sqrt_mul m v).map_eq,
      Measure.map_apply (by fun_prop) (show MeasurableSet (interval m v z) from measurableSet_Icc)]
  unfold nominal
  congr 1
  ext x
  rw [mem_preimage,mem_interval_iff_abs_sub_le_sqrt,add_sub_cancel_left,abs_mul,abs_of_pos hp,
    mul_comm z, mul_le_mul_iff_right₀ hp,abs_le]
  rfl

theorem measure_gaussianPosterior_credible_eq_nominal (hw : 0 < w) (hv : 0 < v) (z y : ℝ) :
    gaussianPosterior 0 w v y (credible w v z y) = nominal z :=
  measure_gaussianReal_interval_eq_nominal _
      (show 0 < shrinkVariance w v by unfold shrinkVariance;positivity) _

theorem diam_interval_eq (m : ℝ) (v : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    Metric.diam (interval m v z) = 2*z*√(v:ℝ) := by
  rw [interval,Real.diam_Icc (by linarith [show 0 ≤ z*√(v:ℝ) by positivity] :
    m-z*√(v:ℝ) ≤ m+z*√(v:ℝ))]
  ring

end NonparametricBayes.CredibleInterval
