/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MarginalTerm

/-! # Effective dimension and diagonal comparison
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.1)–(2.4), p. 5. The comparison constant B is the square of the paper's C. All real precisions n ≥ 1 are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

/-- The problem is mildly ill-posed: the squared singular values are within a factor `B` of `freq
i ^ (-2 * p)`. -/
def mild (k : Seq) (p B : ℝ) :=
  0 ≤ p ∧ 1 ≤ B ∧ ∀ i, (freq i)^(-2*p)/B ≤ k i^2 ∧ k i^2 ≤ B*(freq i)^(-2*p)

def degree (a p : ℝ) := 2*a+2*p+1
def rateSq (a p n : ℝ) := (effective a p n)^(1+2*p)/n

variable {k : Seq} {n a p B : ℝ}

theorem mild.pos (h : mild k p B) : 0 < B := zero_lt_one.trans_le h.2.1

theorem mild.ne_zero (h : mild k p B) (i : ℕ) : k i ≠ 0 := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hb := h.pos
  have hu := (h.2.2 i).1
  intro he
  rw [he,zero_pow (by decide : 2 ≠ 0)] at hu
  exact hu.not_gt (by positivity)

theorem mild.bound_le (h : mild k p B) (i : ℕ) : k i^2 ≤ B :=
  (h.2.2 i).2.trans (mul_le_of_le_one_right h.pos.le
    (rpow_le_one_of_one_le_of_nonpos (freq_ge i) (by linarith [h.1])))

theorem mild.inverse (h : mild k p B) (i : ℕ) :
    (freq i)^(2*p)/B ≤ (k i^2)⁻¹ ∧ (k i^2)⁻¹ ≤ B*(freq i)^(2*p) := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hb := h.pos
  obtain ⟨hl,hu⟩ := h.2.2 i
  rw [neg_mul,rpow_neg hx.le] at hl hu
  have hk := sq_pos_of_ne_zero (h.ne_zero i)
  constructor
  · have he := one_div_le_one_div_of_le hk hu
    simpa [div_eq_mul_inv,mul_comm] using he
  have he := one_div_le_one_div_of_le (by positivity) hl
  simpa [div_eq_mul_inv,mul_comm] using he

theorem one_le_degree (ha : 0 ≤ a) (hp : 0 ≤ p) : 1 ≤ degree a p := by
  unfold degree;linarith

theorem dimension_range_bounds (ha : 0 ≤ a) (hp : 0 ≤ p) (hn : 1 ≤ n) :
    1 ≤ effective a p n ∧ effective a p n ≤ n := by
  refine ⟨one_le_rpow hn (by positivity),?_⟩
  conv_rhs => rw [← rpow_one n]
  exact rpow_le_rpow_of_exponent_le hn ((div_le_one (by positivity)).mpr (one_le_degree ha hp))

theorem dimension_anti {b : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hn : 1 ≤ n) (h : a ≤ b) :
    effective b p n ≤ effective a p n :=
  rpow_le_rpow_of_exponent_le hn (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem effective_rpow_eq (ha : 0 ≤ a) (hp : 0 ≤ p) (hn : 0 < n) :
    (effective a p n)^(degree a p) = n := by
  have h := zero_lt_one.trans_le (one_le_degree ha hp)
  change (n^(1/degree a p))^(degree a p) = n
  rw [← rpow_mul hn.le,one_div,inv_mul_cancel₀ h.ne',rpow_one]

theorem rate_eq (ha : 0 ≤ a) (hp : 0 ≤ p) (hn : 0 < n) :
    rateSq a p n = (effective a p n)^(-2*a) := by
  have he : 0 < effective a p n := by unfold effective;positivity
  rw [rateSq,div_eq_iff hn.ne']
  nth_rw 1 [show 1+2*p = -2*a + degree a p by unfold degree;ring]
  rw [rpow_add he,effective_rpow_eq ha hp hn]

end NonparametricBayes.AdaptiveCredibleBall
