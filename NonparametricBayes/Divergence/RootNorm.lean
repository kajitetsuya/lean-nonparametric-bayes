/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Affinity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Root-density comparisons in Lᵖ
GV (2017), Lemma B.1(v)–(vii), pp. 517–518. The two real functions
may be nonnegative without having mass one. Reciprocals are set to
zero at simultaneous zeros, where the difference also vanishes.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X]

/-- The factorization holds for the full range of positive Lᵖ exponents. -/
theorem density_gap_le (M : Measure X) {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm (fun x => f x - g x) p M ≤
      eLpNorm (fun x => √(f x) + √(g x)) ∞ M *
      eLpNorm (fun x => √(f x) - √(g x)) p M := by
  have he : (fun x => f x - g x) =
      (fun x => √(f x) + √(g x)) • (fun x => √(f x) - √(g x)) := by
    funext x
    change f x - g x = (√(f x) + √(g x)) * (√(f x) - √(g x))
    rw [← sq_sub_sq, sq_sqrt (hf x), sq_sqrt (hg x)]
  rw [he]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p hp

theorem root_density_gap_le (M : Measure X) {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm (fun x => √(f x) - √(g x)) p M ≤
      eLpNorm (fun x => (√(f x) + √(g x))⁻¹) ∞ M *
      eLpNorm (fun x => f x - g x) p M := by
  have he : (fun x => √(f x) - √(g x)) =
      (fun x => (√(f x) + √(g x))⁻¹) • (fun x => f x - g x) := by
    funext x
    change √(f x) - √(g x) = (√(f x) + √(g x))⁻¹ * (f x - g x)
    by_cases hz : √(f x) + √(g x) = 0
    · rw [hz,inv_zero,zero_mul]
      linarith [sqrt_nonneg (f x),sqrt_nonneg (g x)]
    have h : f x - g x = (√(f x) + √(g x)) * (√(f x) - √(g x)) := by
      rw [← sq_sub_sq, sq_sqrt (hf x), sq_sqrt (hg x)]
    rw [h,inv_mul_cancel_left₀ hz]
  rw [he]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p hp

theorem density_gap_le_sup (M : Measure X) (f g : X → ℝ) {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm (fun x => f x - g x) p M ≤
      eLpNorm (fun x => f x - g x) ∞ M * M univ ^ (1 / p.toReal) := by
  simpa using (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := M)
    (f := fun x => f x - g x) le_top hp)

/-- Identify the Hellinger distance with its root-density L² expression
under any σ-finite common reference measure. -/
theorem eLpNorm_eq_hellingerSq_rpow {P Q M : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite M] (hp : P ≪ M) (hq : Q ≪ M) :
    eLpNorm (fun x => √(P.rnDeriv M x).toReal - √(Q.rnDeriv M x).toReal) 2 M =
      hellingerSq P Q ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop),
    hellingerSq_reference hp hq]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  simp only [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

end NonparametricBayes
