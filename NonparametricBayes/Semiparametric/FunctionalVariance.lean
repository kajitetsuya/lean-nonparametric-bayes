/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SequenceFunctional
public import NonparametricBayes.Semiparametric.WhiteNoiseLimit
public import NonparametricBayes.Semiparametric.VarianceMatching

/-! # Two variances of a linear functional
GV (2017), Theorem 12.17, p. 386. The posterior variance exceeds the frequentist variance by exactly the prior variance of the scaled bias.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def sampleVar (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) :=
  spread c (fun i => squared (gain (v i) σ))

def postVar (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) :=
  spread c (fun i => squared (√(gain (v i) σ)))

def displacement (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (i : ℕ) :=
  c i * (-σ / ((v i:ℝ)+σ^2))

def bias (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) :=
  linearSeries (displacement c v σ)

/-- The total variation distance between the sampling law of the scaled estimate and the centered
posterior law of the functional. -/
def gap (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (t : ℕ → ℝ) :=
  tvDist (gaussianReal (bias c v σ t) (sampleVar c v σ)) (gaussianReal 0 (postVar c v σ))

theorem bias_eq (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (t : ℕ → ℝ) :
    bias c v σ t = ordered fun i => c i * drift (v i) (t i) σ := by
  unfold bias linearSeries
  congr 1
  funext i
  unfold displacement drift
  ring

theorem sampleVar_eq (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) :
    (sampleVar c v σ:ℝ) = ∑' i, c i^2 * gain (v i) σ ^ 2 := spread_coe _ _

theorem postVar_eq (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) :
    (postVar c v σ:ℝ) = ∑' i, c i^2 * gain (v i) σ := by
  rw [postVar,spread_coe]
  apply tsum_congr
  intro i
  change c i^2 * √(gain (v i) σ)^2 = _
  rw [sq_sqrt (gain_mem_Icc_zero _ _).1]

variable {c t : ℕ → ℝ} {v : ℕ → ℝ≥0} {σ : ℝ}

theorem post_summable (hc : compatible c v) (hs : σ ≠ 0) :
    Summable fun i => c i^2 * gain (v i) σ := by
  unfold compatible at hc
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (gain_mem_Icc_zero _ _).1)
    (fun i => ?_) (hc.div_const (σ^2))
  rw [gain_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_add_of_nonneg_left (v i).coe_nonneg)

theorem var_le (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) (i : ℕ) :
    c i^2 * gain (v i) σ ^ 2 ≤ c i^2 * gain (v i) σ := by
  obtain ⟨h₀,h₁⟩ := gain_mem_Icc_zero (v i) σ
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem sample_summable (hc : compatible c v) (hs : σ ≠ 0) :
    Summable fun i => c i^2 * gain (v i) σ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => by positivity) (var_le c v σ) (post_summable hc hs)

theorem displacement_sq (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (hs : σ ≠ 0) (i : ℕ) :
    displacement c v σ i ^ 2 * (v i:ℝ) = c i^2*gain (v i) σ - c i^2*gain (v i) σ^2 := by
  rw [displacement,gain_eq]
  have h : 0 < (v i:ℝ)+σ^2 := by positivity
  field_simp
  ring

theorem displacement_compatible (hc : compatible c v) (hs : σ ≠ 0) :
    compatible (displacement c v σ) v :=
  ((post_summable hc hs).sub (sample_summable hc hs)).congr fun i =>
    (displacement_sq c v hs i).symm

theorem spread_eq_postVar (hc : compatible c v) (hs : σ ≠ 0) :
    (spread (displacement c v σ) v:ℝ) = (postVar c v σ:ℝ)-sampleVar c v σ := by
  rw [spread_coe,postVar_eq,sampleVar_eq]
  simp_rw [displacement_sq c v hs]
  exact (post_summable hc hs).tsum_sub (sample_summable hc hs)

end NonparametricBayes.WhiteNoise
