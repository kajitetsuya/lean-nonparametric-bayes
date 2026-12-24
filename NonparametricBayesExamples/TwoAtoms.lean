/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Two positive atoms refute the left inclusion of GV (2017), (8.8), p. 199

On a two-point counting space all expressions can be evaluated by addition and
maximum. With k = 2, failure of the KL part alone excludes the candidate.
-/
@[expose] public section
namespace NonparametricBayes.Examples
open Real

/-- A pair of strictly positive mass functions with the requested Hellinger and
likelihood-ratio bound, even though the KL divergence exceeds the squared radius. -/
theorem two_atom_obstruction :
    ∃ p₁ p₂ q₁ q₂ ε : ℝ,
      0 < p₁ ∧ 0 < p₂ ∧ 0 < q₁ ∧ 0 < q₂ ∧ p₁ + p₂ = 1 ∧ q₁ + q₂ = 1 ∧ 0 < ε ∧
      √((√p₁ - √q₁)^2 + (√p₂ - √q₂)^2) * max (p₁ / q₁) (p₂ / q₂) < 2 * ε ∧
      ε^2 < p₁ * log (p₁ / q₁) + p₂ * log (p₂ / q₂) := by
  refine ⟨1/2, 1/2, 3/5, 2/5, 1/10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have h₁ : (547:ℝ)/1000 < √(1/2) * √(3/5) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have h₂ : (447:ℝ)/1000 < √(1/2) * √(2/5) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hh : √((√(1/2) - √(3/5))^2 + (√(1/2) - √(2/5))^2) < (4:ℝ)/25 := by
      apply (Real.sqrt_lt' (by norm_num)).mpr
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/5), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/5)]
    rw [max_eq_right (by norm_num : (1:ℝ)/2 / (3/5) ≤ 1/2 / (2/5))]
    linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num :
      (0:ℝ) < ((1/2 / (3/5)) * (1/2 / (2/5)))⁻¹)
    rw [Real.log_inv, Real.log_mul (by norm_num) (by norm_num)] at h
    linarith

end NonparametricBayes.Examples
