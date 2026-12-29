/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScalarVersion

/-! # Consistency for any sequence of posterior versions
Gaussian posterior risk from GV (2017), Theorem 9.21, p. 257. Noise variances can decrease at any rate if shrinkage tends to one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology

variable {w v : ℕ → ℝ≥0}

theorem posterior_tail_le (t : ℝ) {v w : ℝ≥0} (hv : 0 < v)
    {Q : Kernel ℝ ℝ} [IsFiniteKernel Q]
    (hQ : IsPosterior (gaussianReal 0 w) (gaussianObservation v) Q) {ε : ℝ} (he : 0 < ε) :
    (∫⁻ y, Q y {x | ε ≤ |x-t|} ∂gaussianReal t v) ≤
      ENNReal.ofReal (coordinateRisk 0 t w v / ε^2) := by
  have hh : 0 < ENNReal.ofReal (ε^2) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_div_of_pos (by positivity),
      ← lintegral_gaussianReal_eq_ofReal_coordinateRisk t hv hQ,div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hh.ne')]
  apply lintegral_mono
  intro y
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (show Measurable (fun x : ℝ => ENNReal.ofReal ((x-t)^2)) by fun_prop).aemeasurable
    hh.ne' ENNReal.ofReal_ne_top)
  intro x hx
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ he.le hx 2).trans_eq (sq_abs _))

theorem shrinkVariance_eq_shrinkage_mul (w v : ℝ≥0) :
    (shrinkVariance w v:ℝ) = shrinkage w v*(v:ℝ) := by
  simp only [shrinkVariance,shrinkage,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
  ring

theorem tendsto_shrinkVariance (ha : Tendsto (fun n => shrinkage (w n) (v n)) atTop (𝓝 1))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (shrinkVariance (w n) (v n):ℝ)) atTop (𝓝 0) := by
  simp_rw [shrinkVariance_eq_shrinkage_mul]
  simpa using ha.mul hv

theorem tendsto_coordinateRisk (t : ℝ)
    (ha : Tendsto (fun n => shrinkage (w n) (v n)) atTop (𝓝 1))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => coordinateRisk 0 t (w n) (v n)) atTop (𝓝 0) := by
  simpa [coordinateRisk] using!
    ((((ha.const_sub 1).mul_const (0-t)).pow 2).add ((ha.pow 2).mul hv)).add
      (tendsto_shrinkVariance ha hv)

theorem expected_consistency (t : ℝ)
    (ha : Tendsto (fun n => shrinkage (w n) (v n)) atTop (𝓝 1))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < v n) {Q : ℕ → Kernel ℝ ℝ} [∀ n, IsFiniteKernel (Q n)]
    (hQ : ∀ᶠ n in atTop, IsPosterior (gaussianReal 0 (w n)) (gaussianObservation (v n)) (Q n))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => ∫⁻ y, Q n y {x | ε ≤ |x-t|} ∂gaussianReal t (v n)) atTop (𝓝 0) := by
  have hh := ENNReal.tendsto_ofReal ((tendsto_coordinateRisk t ha hv).div_const (ε^2))
  rw [zero_div,ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hp,hQ] with n hn h using posterior_tail_le t hn h he

end NonparametricBayes.CredibleInterval
