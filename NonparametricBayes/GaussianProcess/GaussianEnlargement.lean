/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianHalfspaces
public import NonparametricBayes.GaussianProcess.BanachAnderson

/-! # A covariance enlargement bound
GV (2017), Theorem 11.20, pp. 319–320. Take the open
neighborhood of the covariance directions themselves.
Compare its complement to each smaller closed centered
ball before passing to the limit in radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def covarianceTube (μ : Measure E) (M r : ℝ) :=
  ⋃ y ∈ shiftBody μ M, ball y r

theorem isOpen_covarianceTube (μ : Measure E) (M r : ℝ) :
    IsOpen (covarianceTube μ M r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

variable [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]
    {M r s : ℝ}

/-- Positive slack in the radius handles all separating functionals,
including those with zero variance. -/
theorem exists_dualSize_le_one (hc : (∫ x, x ∂μ) = 0) (hm : 0 < M) (hr : 0 < r) (hs : s < r)
    {w : E} (hw : w ∉ covarianceTube μ M r) :
    ∃ (K : StrongDual ℝ E) (t : ℝ), dualSize μ K ≤ 1 ∧
      (∀ x ∈ closedBall (0:E) s, K x ≤ t) ∧ t+M < K w := by
  have hd : ∀ y ∈ shiftBody μ M, r ≤ dist w y := by
    intro y hy
    exact le_of_not_gt fun hh => hw (mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr hh⟩)
  obtain ⟨L,hL,he⟩ := exists_shiftBody_separation hc hm.le hr hd
  let d := dualSize μ L + (r-s)/(2*M)
  have hrs := sub_pos.mpr hs
  have hv : dualSize μ L < d := lt_add_of_pos_right _ (by positivity)
  have hp := (dualSize_nonneg μ L).trans_lt hv
  refine ⟨d⁻¹ • L,d⁻¹*s,?_,?_,?_⟩
  · rw [dualSize_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hv.le
  · intro x hx
    rw [smul_apply,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
    have hh := (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    rw [Real.norm_eq_abs] at hh
    rw [mem_closedBall,dist_zero_right] at hx
    exact (le_abs_self _).trans (hh.trans hx)
  rw [smul_apply,smul_eq_mul,lt_inv_mul_iff₀ hp,mul_add,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hd' : d*M = dualSize μ L*M + (r-s)/2 := by unfold d;field_simp
  rw [hd']
  linarith

theorem gaussian_tube_product_le (hc : (∫ x, x ∂μ) = 0) (hm : 0 < M) (hr : 0 < r) :
    μ (ball 0 r) * μ (covarianceTube μ M r)ᶜ ≤ ENNReal.ofReal (exp (-(M^2/5))) := by
  obtain ⟨hmon,he⟩ := ball_inner_sequence (0:E) r
  rw [← he,hmon.measure_iUnion,ENNReal.iSup_mul]
  apply iSup_le
  intro n
  let I := ↥((covarianceTube μ M r)ᶜ)
  have hs : r-1/((n:ℝ)+1) < r := sub_lt_self _ (by positivity)
  choose L t hl ha hw using fun x : I => exists_dualSize_le_one hc hm hr hs x.property
  have hu := gaussian_halfspaces_le hc L t hl (fun x hx i => ha i x hx) hm
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hu
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩

theorem measure_compl_covarianceTube_le (hc : (∫ x, x ∂μ) = 0) (hm : 0 < M) (hr : 0 < r)
    {t : ℝ} (h : ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r)) :
    μ (covarianceTube μ M r)ᶜ ≤ ENNReal.ofReal (exp (t-M^2/5)) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (exp_pos (-t))).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add_eq_sub,
    show t-M^2/5-t = -(M^2/5) by ring]
  exact (mul_le_mul' h le_rfl).trans (gaussian_tube_product_le hc hm hr)

end NonparametricBayes
