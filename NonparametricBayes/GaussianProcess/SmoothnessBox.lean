/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ComponentPrice

/-! # The local price of a one-sided smoothness box
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Assumptions 1 and 2, PDF pp. 9–10. The uniform law on an
interval contributes a logarithmic side-length cost per coordinate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open scoped Topology

def smoothLaw (a b : ℝ) := ProbabilityTheory.cond volume (Icc a b)

theorem isProbabilityMeasure_smoothLaw {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (smoothLaw a b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem measure_smoothLaw_Icc_eq {a b x h : ℝ} (hab : a < b) (hh : 0 < h)
    (hx : a ≤ x-h) (hy : x ≤ b) :
    smoothLaw a b (Icc (x-h) x) = ENNReal.ofReal (exp (-log ((b-a)/h))) := by
  rw [smoothLaw,cond_apply measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc hx hy),Real.volume_Icc,Real.volume_Icc,
    sub_sub_cancel,exp_neg,exp_log (by have := sub_pos.mpr hab;positivity),inv_div,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hab),ENNReal.div_eq_inv_mul]

theorem le_box_price {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, a ≤ x i-h) (hy : ∀ i, x i ≤ b) :
    letI := isProbabilityMeasure_smoothLaw hab
    ENNReal.ofReal (exp (-(m*log ((b-a)/h)))) ≤
      Measure.pi (fun _ : Fin m => smoothLaw a b) (Set.pi univ fun i => Icc (x i-h) (x i)) := by
  let _ := isProbabilityMeasure_smoothLaw hab
  have he : (m:ℝ)*log ((b-a)/h) = ∑ _ : Fin m, log ((b-a)/h) := by simp
  rw [he]
  exact le_rectangle (μ := fun _ : Fin m => smoothLaw a b)
    (v := fun _ => log ((b-a)/h)) (fun i => (measure_smoothLaw_Icc_eq hab hh (hx i) (hy i)).ge)

theorem eventually_box_inside_le {a : ℝ} {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, a < x i) :
    ∀ᶠ n : ℕ in atTop, ∀ i, a ≤ x i-1/(log n)^2 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun n : ℕ => 1/(log n)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht)
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hh.eventually (ge_mem_nhds (sub_pos.mpr (hx i)))] with n hn
  linarith

end NonparametricBayes.DeepGaussianProcess
