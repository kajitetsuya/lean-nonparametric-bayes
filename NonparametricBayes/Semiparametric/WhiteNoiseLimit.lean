/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.AffineLimit
public import NonparametricBayes.Semiparametric.NoiseDistributions

/-! # Two weighted Gaussian limits
GV (2017), Theorem 12.16, p. 385. Arbitrary vanishing standard deviation and countably many coordinates. The sampling result is pointwise at every compatible truth and hence also prior almost surely.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {J A : Type*} {w v : J → ℝ≥0} {t : J → ℝ}
    {l : Filter A} {s : A → ℝ}

theorem drift_envelope_le (hv : ∀ i, 0 < v i) (w : J → ℝ≥0) (t : J → ℝ) (σ : ℝ) (i : J) :
    (w i:ℝ)*drift (v i) (t i) σ ^ 2 ≤ ((w i / v i : ℝ≥0):ℝ)*t i^2 := by
  rw [NNReal.coe_div]
  refine (mul_le_mul_of_nonneg_left (sq_drift_le_sq_div (hv i) (t i) σ) (w i).coe_nonneg).trans ?_
  have h : 0 < (v i:ℝ) := hv i
  field_simp
  nlinarith [mul_nonneg (w i).coe_nonneg (sq_nonneg (t i))]

variable [Countable J] [MeasurableSpace (Space J)] [BorelSpace (Space J)]
    [l.IsCountablyGenerated]

theorem tendsto_sampling (hv : ∀ i, 0 < v i) (hw : Summable fun i => (w i:ℝ))
    (ht : finiteEnergy (fun i => w i / v i) t) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun n => encodedLaw w (sampling v t (s n))) l (𝓝 (encodedLaw w (standard J))) := by
  unfold sampling
  exact tendsto_weak_affine hw ht (fun n => drift_envelope_le hv w t (s n))
    (fun n i => gain_mem_Icc_zero (v i) (s n)) (fun i => tendsto_drift (hv i) (t i) hs)
    (fun i => tendsto_gain (hv i) hs)

theorem tendsto_conditional (hv : ∀ i, 0 < v i) (hw : Summable fun i => (w i:ℝ))
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun n => encodedLaw w (conditional v (s n))) l (𝓝 (encodedLaw w (standard J))) := by
  unfold conditional
  refine tendsto_weak_affine hw (show Summable (fun _ : J => (0:ℝ)) from summable_zero) (by simp)
    (fun n i => sqrt_gain_mem_Icc_zero (v i) (s n)) (fun _ => tendsto_const_nhds) ?_
  intro i
  simpa only [sqrt_one] using (tendsto_gain (hv i) hs).sqrt

theorem ae_tendsto_encodedLaw (hv : ∀ i, 0 < v i) (hw : Summable fun i => (w i:ℝ))
    (hs : Tendsto s l (𝓝 0)) :
    ∀ᵐ x ∂sequenceLaw (fun _ => 0) v,
      Tendsto (fun n => encodedLaw w (sampling v x (s n))) l (𝓝 (encodedLaw w (standard J))) :=
  (ae_finiteEnergy_truth hv hw).mono fun _ hx => tendsto_sampling hv hw hx hs

/-- The noise level `1 / √n`. -/
def noise (n : ℕ) : ℝ := (√(n:ℝ))⁻¹

theorem tendsto_noise : Tendsto noise atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem whiteNoise_bernstein_von_mises (hv : ∀ i, 0 < v i) (hw : Summable fun i => (w i:ℝ))
    (ht : finiteEnergy (fun i => w i / v i) t) :
    Tendsto (fun n => encodedLaw w (sampling v t (noise n))) atTop
      (𝓝 (encodedLaw w (standard J))) ∧
    Tendsto (fun n => encodedLaw w (conditional v (noise n))) atTop
      (𝓝 (encodedLaw w (standard J))) :=
  ⟨tendsto_sampling hv hw ht tendsto_noise,tendsto_conditional hv hw tendsto_noise⟩

end NonparametricBayes.WhiteNoise
