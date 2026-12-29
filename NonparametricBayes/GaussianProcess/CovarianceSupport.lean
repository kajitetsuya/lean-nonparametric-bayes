/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BanachAnderson
public import Mathlib.MeasureTheory.Measure.Support

/-! # Support of a centered Gaussian prior
GV (2017), pp. 318–319. The support is exactly the norm
closure of the covariance directions. The implication from
support uses separation and a degenerate scalar projection.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Real Filter
open scoped Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem convex_covariance_range (μ : Measure E) [IsGaussian μ] :
    Convex ℝ (range (covDirection μ)) := by
  rintro _ ⟨L,rfl⟩ _ ⟨M,rfl⟩ a b _ _ _
  exact ⟨a • L+b • M,by rw [covDirection_add,covDirection_smul,covDirection_smul]⟩

theorem variance_zero_projection_eq (hc : (∫ x, x ∂μ) = 0)
    {L : StrongDual ℝ E} (hz : dualSize μ L = 0) :
    μ.map L = Measure.dirac 0 := by
  have hv := dualSize_sq μ L
  rw [hz,zero_pow (by decide : 2 ≠ 0),covarianceBilinDual_self_eq_variance
    (IsGaussian.memLp_id μ 2 (by simp))] at hv
  rw [IsGaussian.map_eq_gaussianReal L,IsGaussian.integral_dual L,hc,map_zero,← hv,
    Real.toNNReal_zero,gaussianReal_zero_var]

theorem gaussian_support (hc : (∫ x, x ∂μ) = 0) :
    μ.support = closure (range (covDirection μ)) := by
  ext w
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hw
    by_contra hn
    obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ range (covDirection μ), r ≤ dist w x := by
      rw [Metric.mem_closure_iff] at hn
      push Not at hn
      exact hn
    obtain ⟨L,_,hl⟩ := exists_norm_separation (convex_covariance_range μ) hr he
    have hp : 0 < L w := by
      have hh := hl 0 ⟨0,by simp [covDirection]⟩
      rw [map_zero] at hh
      exact hr.trans_le (by linarith)
    have hz : dualSize μ L = 0 := by
      by_contra hh
      have ht := (dualSize_nonneg μ L).lt_of_ne (Ne.symm hh)
      obtain ⟨y,⟨M,_,rfl⟩,hy⟩ := exists_mem_shiftBody_and_eq_dualSize hc (div_nonneg hp.le ht.le) L
      rw [div_mul_cancel₀ _ hh] at hy
      linarith [hl _ (mem_range_self M)]
    have hu := hw (L ⁻¹' Ioi 0) (L.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
    rw [← Measure.map_apply L.measurable measurableSet_Ioi,variance_zero_projection_eq hc hz] at hu
    simp at hu
  intro hw S hs
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact (shifted_ball_pos hc (centeredBallMax_gaussian hc) hw hr).trans_le (measure_mono hsub)

theorem gaussian_small_ball_of_support (hc : (∫ x, x ∂μ) = 0) {w : E} (hw : w ∈ μ.support)
    {r : ℝ} (hr : 0 < r) :
    gaussianConcentration μ w r ≤ -log (μ.real (ball w r)) ∧
      -log (μ.real (ball w r)) ≤ gaussianConcentration μ w (r/2) := by
  rw [gaussian_support hc] at hw
  exact gaussian_small_ball_exponent hc hw hr

end NonparametricBayes
