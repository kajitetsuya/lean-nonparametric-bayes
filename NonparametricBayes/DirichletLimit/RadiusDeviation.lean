/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GaussianHalf
public import NonparametricBayes.Dirichlet.GammaTilt

/-! # Dimension-free gamma radius concentration
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Chernoff bounds for every positive real shape.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

theorem radius_chernoff_le {a : ℝ≥0} {s r : ℝ}
    (hs : 0 < s) (hsq : s^2 = 2*(a:ℝ)) (hr : 0 < r) :
    exp (-(1-s/r)*(r^2/2))*mgf id (gammaCell a) (1-s/r) ≤ exp (-(r-s)^2/2) := by
  have h₀ := div_pos hs hr
  rw [mgf_gammaCell_eq a (by linarith),sub_sub_cancel,rpow_def_of_pos h₀,← exp_neg,
    ← exp_add,exp_le_exp,show -(log (s/r)*↑a) = log (r/s)*↑a by rw [← neg_mul,← log_inv,inv_div]]
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hs)) a.coe_nonneg
  have he : (a:ℝ)*(r/s-1) = s*r/2-a := by
    field_simp
    nlinarith [congrArg (fun z => z*r) hsq]
  have hr' : -(1-s/r)*(r^2/2) = -(r^2)/2+s*r/2 := by field_simp;ring
  rw [hr']
  linarith

theorem radius_le {a : ℝ≥0} {s t : ℝ} (hs : 0 < s)
    (hsq : s^2 = 2*(a:ℝ)) (ht : 0 < t) :
    (gammaCell a).real {x | s+t ≤ radius x} ≤ exp (-t^2/2) := by
  have hr := add_pos hs ht
  have h₀ : 0 ≤ 1-s/(s+t) := sub_nonneg.mpr ((div_le_one hr).mpr (by linarith))
  have h₁ : 1-s/(s+t) < 1 := sub_lt_self _ (div_pos hs hr)
  have he := (measure_ge_le_exp_mul_mgf (μ := gammaCell a) (X := id)
    ((s+t)^2/2) h₀ (gammaCell_integrable_exp a h₁)).trans (radius_chernoff_le hs hsq hr)
  rw [add_sub_cancel_left] at he
  refine (measureReal_mono ?_).trans he
  intro x hx
  change s+t ≤ √(2*x) at hx
  change (s+t)^2/2 ≤ x
  linarith [(le_sqrt' hr).mp hx]

theorem measureReal_radius_lt_sub_le {a : ℝ≥0} {s t : ℝ} (hs : 0 < s)
    (hsq : s^2 = 2*(a:ℝ)) (ht : 0 < t) :
    (gammaCell a).real {x | radius x < s-t} ≤ exp (-t^2/2) := by
  by_cases hr : 0 < s-t
  · have h₀ : 1-s/(s-t) ≤ 0 := sub_nonpos.mpr ((one_le_div hr).mpr (by linarith))
    have he := (measure_le_le_exp_mul_mgf (μ := gammaCell a) (X := id)
      ((s-t)^2/2) h₀ (gammaCell_integrable_exp a (by linarith : 1-s/(s-t) < 1))).trans
      (radius_chernoff_le hs hsq hr)
    rw [show s-t-s = -t by ring,neg_sq] at he
    refine (measureReal_mono ?_).trans he
    intro x hx
    change √(2*x) < s-t at hx
    change x ≤ (s-t)^2/2
    linarith [(sqrt_lt' hr).mp hx]
  have hz : {x | radius x < s-t} = ∅ :=
    eq_empty_of_forall_notMem fun x => not_lt_of_ge ((le_of_not_gt hr).trans (sqrt_nonneg _))
  rw [hz,measureReal_empty]
  exact (exp_pos _).le

theorem measureReal_gammaCell_le {a : ℝ≥0} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    (gammaCell a).real {x | t < |radius x-radius a|} ≤ 2*exp (-t^2/2) := by
  have hs : 0 < radius a := by unfold radius; positivity
  have he : radius a ^ 2 = 2*(a:ℝ) := sq_sqrt (by positivity)
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (radius_le hs he ht) (measureReal_radius_lt_sub_le hs he ht)))
  intro x hx
  change t < |radius x-radius a| at hx
  change radius a + t ≤ radius x ∨ radius x < radius a - t
  rcases lt_abs.mp hx with h|h
  · left;linarith
  right;linarith

end NonparametricBayes.KieferCoupling
