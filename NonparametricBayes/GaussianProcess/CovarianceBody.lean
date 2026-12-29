/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianTilt
public import Mathlib.Algebra.QuadraticDiscriminant
public import NonparametricBayes.Testing.UniformSeparator

/-! # Geometry of covariance directions
GV (2017), §11.2 and Proposition 11.19, pp. 318–319.
The unit ball of the covariance space can be described by
the closure in the ambient norm of the covariance directions
with unit standard deviation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem dual_covariance_le (μ : Measure E) (L M : StrongDual ℝ E) :
    |covarianceBilinDual μ L M| ≤ dualSize μ L * dualSize μ M := by
  have he := discrim_le_zero (a := dualSize μ M ^ 2)
    (b := 2*covarianceBilinDual μ L M) (c := dualSize μ L ^ 2) (fun x => by
      linarith [sq_dualSize_eq μ L M x,sq_nonneg (dualSize μ (L+x • M))])
  unfold discrim at he
  apply le_of_sq_le_sq _ (mul_nonneg (dualSize_nonneg _ _) (dualSize_nonneg _ _))
  rw [sq_abs,mul_pow]
  linarith

theorem dualSize_add_le (μ : Measure E) (L M : StrongDual ℝ E) :
    dualSize μ (L+M) ≤ dualSize μ L + dualSize μ M := by
  have h := sq_dualSize_eq μ L M 1
  rw [one_smul] at h
  apply le_of_sq_le_sq _ (add_nonneg (dualSize_nonneg _ _) (dualSize_nonneg _ _))
  linarith [(le_abs_self _).trans (dual_covariance_le μ L M)]

theorem zero_mem_shiftBody {b : ℝ} (hb : 0 ≤ b) : (0 : E) ∈ shiftBody μ b := by
  refine ⟨0,?_,?_⟩
  · simpa [dualSize] using hb
  simp [covDirection]

variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]

theorem convex_shiftBody (μ : Measure E) [IsGaussian μ] (b : ℝ) :
    Convex ℝ (shiftBody μ b) := by
  rintro _ ⟨L,hL,rfl⟩ _ ⟨M,hM,rfl⟩ u v hu hv huv
  refine ⟨u • L+v • M,?_,?_⟩
  · apply (dualSize_add_le μ _ _).trans
    rw [dualSize_smul,dualSize_smul,abs_of_nonneg hu,abs_of_nonneg hv]
    exact (add_le_add (mul_le_mul_of_nonneg_left hL hu)
      (mul_le_mul_of_nonneg_left hM hv)).trans_eq (by rw [← add_mul,huv,one_mul])
  rw [covDirection_add,covDirection_smul,covDirection_smul]

theorem shiftBody_dual_le (hc : (∫ x, x ∂μ) = 0) {b : ℝ} {x : E}
    (hx : x ∈ closure (shiftBody μ b)) (L : StrongDual ℝ E) :
    |L x| ≤ b*dualSize μ L := by
  have he : shiftBody μ b ⊆ {y | |L y| ≤ b*dualSize μ L} := by
    rintro _ ⟨M,hM,rfl⟩
    rw [mem_ofPred_eq,covDirection_apply hc]
    exact (dual_covariance_le μ M L).trans
      (mul_le_mul_of_nonneg_right hM (dualSize_nonneg _ _))
  exact closure_minimal he (isClosed_le L.continuous.abs continuous_const) hx

theorem exists_mem_shiftBody_and_eq_dualSize (hc : (∫ x, x ∂μ) = 0) {b : ℝ} (hb : 0 ≤ b)
    (L : StrongDual ℝ E) :
    ∃ y ∈ shiftBody μ b, L y = b*dualSize μ L := by
  by_cases hz : dualSize μ L = 0
  · exact ⟨0,zero_mem_shiftBody hb,by rw [map_zero,hz,mul_zero]⟩
  have hp := (dualSize_nonneg μ L).lt_of_ne (Ne.symm hz)
  refine ⟨covDirection μ ((b/dualSize μ L) • L),⟨_,?_,rfl⟩,?_⟩
  · rw [mem_ofPred_eq,dualSize_smul,abs_of_nonneg (div_nonneg hb hp.le),div_mul_cancel₀ _ hz]
  rw [covDirection_smul,map_smul,smul_eq_mul,covDirection_apply hc,← dualSize_sq]
  field_simp

theorem covariance_zero_annihilates (hc : (∫ x, x ∂μ) = 0) {L : StrongDual ℝ E}
    (hz : dualSize μ L = 0) {w : E} (hw : w ∈ closure (range (covDirection μ))) :
    L w = 0 := by
  have he : range (covDirection μ) ⊆ {x | L x = 0} := by
    rintro _ ⟨M,rfl⟩
    have hi := dual_covariance_le μ M L
    rw [hz,mul_zero] at hi
    rw [mem_ofPred_eq,covDirection_apply hc]
    exact abs_nonpos_iff.mp hi
  exact closure_minimal he (isClosed_eq L.continuous continuous_const) hw

end NonparametricBayes
