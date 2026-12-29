/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import NonparametricBayes.Dirichlet.GammaRestore

/-! # A quadratic potential for every dyadic split
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The potential pays for the inherited mismatch exactly once.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

/-- Quadratic potential for a mass A on a block of length L. -/
def potential (L A : ℝ) := (A-L)^2/L

theorem abs_sub_le_potential {L A : ℝ} (hL : 0 < L) (ha : 2*L ≤ A) :
    |A-L| ≤ potential L A := by
  rw [abs_of_nonneg (by linarith : 0 ≤ A-L),potential,le_div_iff₀ hL]
  nlinarith [mul_nonneg (show 0 ≤ A-L by linarith) (show 0 ≤ A-2*L by linarith)]

theorem potential_child_le {L A v : ℝ} (hL : 0 < L) (h₀ : 0 ≤ A) (ha : A ≤ 2*L) :
    potential (L/2) (A*v) ≤ 3/4*potential L A + 6*(L*(2*v-1)^2) := by
  have he : A*v-L/2 = ((A-L)+A*(2*v-1))/2 := by ring
  have h₁ := sq_nonneg ((A-L)-2*(A*(2*v-1)))
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ ha 2) (sq_nonneg (2*v-1))
  unfold potential
  rw [he]
  field_simp
  linarith

theorem midpoint_scalar_le (x y z : ℝ) :
    |(x+y)*z|/2 ≤ x^2/4+z^2/2+y^2/4 := by
  rcases le_total 0 ((x+y)*z) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (x-z),sq_nonneg (y-z)]
  rw [abs_of_nonpos h]
  nlinarith [sq_nonneg (x+z),sq_nonneg (y+z)]

theorem abs_le_potential {L : ℝ} (hL : 0 < L) (A v r : ℝ) :
    |A*(2*v-1)-√L*((2*v-1)*r)|/2 ≤
      potential L A/4 + L*(2*v-1)^2/2 + (√L-r)^2/4 := by
  have hs := sqrt_pos.mpr hL
  have he : A*(2*v-1)-√L*((2*v-1)*r) =
      ((A-L)/√L+(√L-r))*(√L*(2*v-1)) := by
    rw [add_mul,← mul_assoc ((A-L)/√L),div_mul_cancel₀ _ hs.ne']
    nlinarith [congrArg (fun z => z*(2*v-1)) (sq_sqrt hL.le)]
  have hh := midpoint_scalar_le ((A-L)/√L) (√L-r) (√L*(2*v-1))
  rw [div_pow,mul_pow,sq_sqrt hL.le] at hh
  rw [he]
  exact hh

theorem potential_le_potential_add {L A v r U : ℝ} (hL : 0 < L) (h₀ : 0 ≤ A) (ha : A ≤ 2*L)
    (hu : L*(2*v-1)^2 ≤ U) (hr : (√L-r)^2 ≤ 2*U) :
    potential (L/2) (A*v) + |A*(2*v-1)-√L*((2*v-1)*r)|/2 ≤
      potential L A + 8*U := by
  linarith [potential_child_le (v := v) hL h₀ ha,abs_le_potential hL A v r,sq_nonneg (√L-r)]

end NonparametricBayes.KieferCoupling
