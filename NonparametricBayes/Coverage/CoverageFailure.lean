/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CoverageShift

/-! # A consistent posterior with vanishing coverage
The finite-sample calculation in GV (2017), p. 383, is used row by row. Prior and noise variances are arbitrary sequences meeting the two scale conditions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology
variable {w v : ℕ → ℝ≥0}

theorem tendsto_shrinkage (hw : ∀ᶠ n in atTop, 0 < w n)
    (ha : Tendsto (fun n => (v n:ℝ)/w n) atTop (𝓝 0)) :
    Tendsto (fun n => shrinkage (w n) (v n)) atTop (𝓝 1) := by
  have hh := (ha.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at hh
  refine hh.congr' ?_
  filter_upwards [hw] with n hn
  have hp : 0 < (w n:ℝ) := hn
  change (1+(v n:ℝ)/w n)⁻¹ = _
  rw [shrinkage,← div_self hp.ne',← add_div,inv_div]

theorem coverage_failure {t : ℝ} (ht : t ≠ 0) (z : ℝ)
    (hw : ∀ᶠ n in atTop, 0 < w n) (hv : ∀ᶠ n in atTop, 0 < v n)
    (ha : Tendsto (fun n => (v n:ℝ)/w n) atTop (𝓝 0))
    (hb : Tendsto (fun n => factor (w n) (v n)) atTop atTop) :
    Tendsto (fun n => gaussianReal t (v n) (covers (w n) (v n) z t)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => |factor (w n) (v n)*t|) atTop atTop := by
    refine (hb.atTop_mul_const (abs_pos.mpr ht)).congr fun n => ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ factor (w n) (v n) by unfold factor;positivity)]
  have hr := (tendsto_const_nhds (x := z)).div (tendsto_shrinkage hw ha).sqrt (by norm_num)
  refine (tendsto_escape hu hr (gaussianReal 0 1)).congr' ?_
  filter_upwards [hw,hv] with n hw' hv' using (exact_coverage hw' hv' t z).symm

theorem tendsto_diam_credible {z : ℝ} (hz : 0 ≤ z) (y : ℕ → ℝ)
    (ha : Tendsto (fun n => shrinkage (w n) (v n)) atTop (𝓝 1))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => Metric.diam (credible (w n) (v n) z (y n))) atTop (𝓝 0) := by
  simp_rw [credible,diam_interval_eq _ _ hz]
  simpa using (tendsto_shrinkVariance ha hv).sqrt.const_mul (2*z)

end NonparametricBayes.CredibleInterval
