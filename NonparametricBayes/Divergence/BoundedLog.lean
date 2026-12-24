/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.BoundedRatioScalar
public import NonparametricBayes.Hellinger.BernsteinBounds
public import NonparametricBayes.Hellinger.Centering

/-! # Log moments under a bounded likelihood ratio
GV (2017), Lemma B.3, p. 519. The first two conclusions are for the raw
log ratio, not its centered version. Both measures can have finite mass
different from one. The candidate may charge sets missed by the truth.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {M : ℝ}

/-- Equation (B.3) in its unscaled normalization. -/
theorem exponential_remainder_bound (ha : P ≪ Q) (hm : 1 ≤ M)
    (hb : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ M) :
    (∫⁻ x, ENNReal.ofReal (Real.exp |llr P Q x| - 1 - |llr P Q x|) ∂P) ≤
      ENNReal.ofReal (2*M) * hellingerSq P Q := by
  have hf : Measurable (fun x => Real.exp |llr P Q x| - 1 - |llr P Q x|) := by fun_prop
  rw [lintegral_ofReal_eq_lintegral_density ha hf, hellingerSq_eq_lintegral_of_ac ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hb] with x hx
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2*M)]
  exact ENNReal.ofReal_le_ofReal (bounded_ratio_remainder ENNReal.toReal_nonneg hm hx)

/-- The library's squared Bernstein kernel includes an additional factor two. -/
theorem bounded_ratio_bernstein (ha : P ≪ Q) (hm : 1 ≤ M)
    (hb : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ M) :
    bernsteinSq P Q 1 ≤ ENNReal.ofReal (4*M) * hellingerSq P Q := by
  have h := exponential_remainder_bound ha hm hb
  rw [bernsteinSq_of_ac ha, show (4:ℝ)*M = 2*(2*M) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  simp only [bernsteinKernel, one_mul, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  exact mul_le_mul' le_rfl h

/-- Equation (B.4), with a factorial coefficient for every integer k ≥ 2. -/
theorem bounded_ratio_logMoment (ha : P ≪ Q) (hm : 1 ≤ M)
    (hb : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ M) {k : ℕ} (hk : 2 ≤ k) :
    logMoment P Q k ≤ ENNReal.ofReal (k.factorial * (2*M)) * hellingerSq P Q := by
  rw [logMoment_of_ac ha, ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  apply le_trans _ (mul_le_mul' le_rfl (exponential_remainder_bound ha hm hb))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [Real.rpow_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_factorial_remainder (abs_nonneg _) hk)

end NonparametricBayes
