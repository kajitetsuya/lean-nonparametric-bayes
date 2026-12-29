/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# A bounded likelihood comparison score

GV (2017), Lemma D.2, p. 534. Instead of introducing auxiliary densities,
use a reciprocal pair of scores directly. The excess in the scalar inequality
is one square. The inputs are square roots of densities.
-/
@[expose] public section
noncomputable section
namespace NonparametricBayes

/-- On common zeros use one. On positive total mass this is (a+2b)/(2a+b). -/
def testScore (a b : ℝ) : ℝ := 1 + (b-a)/(2*a+b)

theorem testScore_eq_add_two {a b : ℝ} (h : 0 < 2*a+b) :
    testScore a b = (a+2*b)/(2*a+b) := by
  unfold testScore
  apply (eq_div_iff h.ne').mpr
  rw [add_mul, div_mul_cancel₀ _ h.ne']
  ring

theorem testScore_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < testScore a b := by
  by_cases h : 0 < 2*a+b
  · rw [testScore_eq_add_two h]
    exact div_pos (by linarith) h
  have h0 : 2*a+b = 0 := by linarith
  simp [testScore, h0]

theorem testScore_swap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    testScore a b * testScore b a = 1 := by
  by_cases h : 0 < 2*a+b
  · have h' : 0 < 2*b+a := by linarith
    rw [testScore_eq_add_two h, testScore_eq_add_two h', add_comm a (2*b), add_comm b (2*a)]
    field_simp
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  simp [testScore, ha0, hb0]

/-- Exact slack certificate for the constants 1/6 and 1 in GV D.2.
No positivity requirement on the perturbation z. -/
theorem testScore_square_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    6*z^2 + b^2 + 6*(z-a)^2 - (6*z^2*testScore a b + a^2 + (b-a)^2) =
      (if 2*a+b = 0 then 6*z^2 else 2*a*(b-a-3*(z-a))^2/(2*a+b)) := by
  by_cases h : 0 < 2*a+b
  · rw [testScore_eq_add_two h, ite_eq_right h.ne']
    apply (eq_div_iff h.ne').mpr
    rw [sub_mul, add_mul (6*z^2*((a+2*b)/(2*a+b)) + a^2),
      add_mul (6*z^2*((a+2*b)/(2*a+b))), mul_assoc (6*z^2), div_mul_cancel₀ _ h.ne']
    ring
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  simp [testScore, ha0, hb0]

theorem sq_mul_testScore_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    6*(z^2*testScore a b) + a^2 + (b-a)^2 ≤ 6*z^2 + b^2 + 6*(z-a)^2 := by
  rw [← mul_assoc, ← sub_nonneg, testScore_square_eq ha hb]
  split <;> positivity

end NonparametricBayes
