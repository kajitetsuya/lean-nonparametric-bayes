/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.AdaptiveScores

/-! # Clean scores, local perturbations, and outliers
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Equations (9) and (23)–(25), PDF pp. 7 and 11. Work in noise
standard deviation units. Only the variation over the clean noise
window and a global quadratic envelope enter the estimates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

def score (w d z : ℝ) := w*(d*z-d^2/2)
def normalScore (b z : ℝ) := b*z-b^2/2
def penalty (w f y : ℝ) := -(w*(f-y)^2/2)
/-- The weight function that equals `α` for `|y| ≤ T` and decays like `α * (T / y) ^ 2` beyond. -/
def hard (α T y : ℝ) := α / max 1 ((y/T)^2)

theorem penalty_sub_penalty_eq_score (w f s y : ℝ) :
    penalty w f y - penalty w s y = score w (f-s) (y-s) := by
  unfold penalty score;ring

theorem penalty_nonpos {w : ℝ} (hw : 0 ≤ w) (f y : ℝ) : penalty w f y ≤ 0 :=
  neg_nonpos.mpr (by positivity)

theorem neg_le_penalty {w f y F T : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hy : w*y^2 ≤ T^2) (hf : |f| ≤ F) : -(T^2+F^2) ≤ penalty w f y := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at h₁
  unfold penalty
  linarith [mul_le_mul_of_nonneg_left (sq_nonneg (f+y)) hw.1,
    mul_le_mul_of_nonneg_right hw.2 (sq_nonneg f)]

theorem hard_bounds {α T : ℝ} (hl : α ∈ Icc (0:ℝ) 1) (ht : 0 < T) (y : ℝ) :
    hard α T y ∈ Icc (0:ℝ) α ∧ hard α T y*y^2 ≤ α*T^2 := by
  have hh : 1 ≤ max 1 ((y/T)^2) := le_max_left _ _
  have hp := zero_lt_one.trans_le hh
  unfold hard
  refine ⟨⟨div_nonneg hl.1 hp.le,div_le_self hl.1 hh⟩,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl.1
  have h := le_max_right (1:ℝ) ((y/T)^2)
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos ht)] at h
  rwa [mul_comm,div_pow]

theorem hard_eq (α : ℝ) {T y : ℝ} (ht : 0 < T) (hy : |y| ≤ T) :
    hard α T y = α := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h
  rw [hard,div_pow,max_eq_left ((div_le_one (sq_pos_of_pos ht)).mpr h),div_one]

variable {w a d z b c h : ℝ}

theorem neg_le_score (hw : w ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hd : |d| ≤ h) (he : |(w-a)*z| ≤ b) :
    -(2*h^2+b^2) ≤ score w d z + normalScore (-(a*d)) z := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁ h₂
  have h₃ : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  unfold score normalScore
  linarith [mul_le_mul_of_nonneg_right hw.2 (sq_nonneg d),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg d),sq_nonneg (2*d+(w-a)*z),sq_nonneg b]

theorem score_add_sq_le_normalScore (hc : 0 < c) (ha : c ≤ a*(1-a)) (hw : |w-a| ≤ c/4)
    (he : |(w-a)*z| ≤ b) :
    score w d z + c/4*d^2 ≤ normalScore (a*d) z + 2*b^2/c := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁
  have hh : 3*c/4 ≤ w-a^2 := by linarith [(abs_le.mp hw).1]
  have hu : (w-a)*z*d ≤ c/8*d^2 + 2*b^2/c := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hc]
    linarith [sq_nonneg (c*d-4*((w-a)*z))]
  unfold score normalScore
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg d)]

end NonparametricBayes.RobustRegression
