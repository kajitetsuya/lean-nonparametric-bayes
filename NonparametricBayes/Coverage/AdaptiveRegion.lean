/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallFamily

/-! # Posterior content and frequentist inclusion are distinct
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.7), (3.1)–(3.2), pp. 6–7. The region is a ball in all of ℝ^ℕ under the extended distance, while (3.2) restricts to ℓ²; inclusion of an ℓ² truth is unaffected. For every smoothness at most zero the radius is defined to be infinite. For positive smoothness the squared-radius quantile is exact.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

def squaredRadius (k : Seq) (n a p : ℝ) : ℝ≥0∞ :=
  if 0 < a then ENNReal.ofReal (cutoff (variance k n a) p) else ⊤

def region (k : Seq) (n a p L : ℝ) (y : Seq) :=
  ball (estimate k n a y) (ENNReal.ofReal (L^2)*squaredRadius k n a p)

/-- The observations for which the ball with inflation `L`, centered at the posterior mean for the
selected smoothness `f y`, contains the truth `t`. -/
def coverage (k t : Seq) (n p L : ℝ) (f : Seq → ℝ) :=
  {y | t ∈ region k n (f y) p L y}

theorem squaredRadius_measurable (k : Seq) (n : ℝ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Measurable (fun a => squaredRadius k n a p) :=
  Measurable.ite measurableSet_Ioi
    ((cutoff_measurable hp).comp (variance_measurable k n)).ennreal_ofReal measurable_const

theorem coverage_measurable (k t : Seq) (n L : ℝ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {f : Seq → ℝ} (hf : Measurable f) : MeasurableSet (coverage k t n p L f) := by
  have he (i : ℕ) := (measurable_pi_apply i).comp (estimate_measurable k n hf)
  have hl : Measurable (fun y => sequenceLoss (estimate k n (f y) y) t) := by
    refine Measurable.tsum fun i => ?_
    exact ((measurable_const.sub (he i)).pow_const 2).ennreal_ofReal
  exact measurableSet_le hl (measurable_const.mul ((squaredRadius_measurable k n hp).comp hf))

theorem zero_region (k : Seq) (n p : ℝ) {L : ℝ} (hL : 0 < L) (y : Seq) :
    region k n 0 p L y = univ := by
  simp [region,ball,squaredRadius,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne']

theorem variance_pos {k : Seq} (hk : ∀ i, k i ≠ 0) {n : ℝ} (hn : 0 < n)
    (a : ℝ) (i : ℕ) : 0 < variance k n a i := by
  have hw := prior_pos a i
  have hu : 0 < transformed k (noise n) i :=
    div_pos (noise_pos hn i) (show 0 < squared (k i) from sq_pos_of_ne_zero (hk i))
  unfold variance shrinkVariance
  positivity

theorem measure_family_region_eq {k : Seq} (hk : ∀ i, k i ≠ 0) {n p : ℝ} (hn : 0 < n)
    (hp : p ∈ Ioo (0:ℝ) 1) {f : Seq → ℝ} (hf : Measurable f) {y : Seq} (hy : 0 < f y) :
    family k n hf y (region k n (f y) p 1 y) = ENNReal.ofReal p := by
  rw [family_eq_sequenceLaw,region,squaredRadius,ite_eq_left hy,one_pow,ENNReal.ofReal_one,one_mul]
  exact ball_eq _ (variance_pos hk hn _ 0) (summable_variance k n hy) hp

theorem coverage_iff (k t : Seq) (n p L : ℝ) {f : Seq → ℝ} {y : Seq} (hy : 0 < f y) :
    y ∈ coverage k t n p L f ↔ sequenceLoss (estimate k n (f y) y) t ≤
      ENNReal.ofReal (L^2)*ENNReal.ofReal (cutoff (variance k n (f y)) p) := by
  simp only [coverage,region,ball,mem_ofPred_eq,squaredRadius,ite_eq_left hy]

end NonparametricBayes.AdaptiveCredibleBall
