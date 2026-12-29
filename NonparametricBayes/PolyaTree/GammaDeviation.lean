/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTilt

/-! # Gamma deviations on a common scale
Castillo (2017), Pólya tree posterior distributions on densities,
Theorem 1, p. 2078. A normalized-gamma proof will apply this
estimate to both the selected component and the total mass.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace NonparametricBayes

theorem gamma_log_le {t : ℝ} (ht : t ≤ 1/2) :
    -log (1-t) ≤ t+2*t^2 := by
  have hp : 0 < 1-t := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]

theorem gamma_cell_chernoff_le (a : ℝ≥0) {A t : ℝ} (ha : (a:ℝ) ≤ A) (ht : t ≤ 1/2) :
    exp (-t*(a+4*A*t))*mgf id (gammaCell a) t ≤ exp (-2*A*t^2) := by
  have hp : 0 < 1-t := by linarith
  rw [mgf_gammaCell_eq a (by linarith : t < 1),rpow_def_of_pos hp,← exp_neg,← exp_add,
    exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (gamma_log_le ht) a.coe_nonneg,
    mul_le_mul_of_nonneg_right ha (sq_nonneg t)]

theorem measureReal_gammaCell_le (a : ℝ≥0) {A t : ℝ} (ha : (a:ℝ) ≤ A)
    (ht : 0 < t) (hu : t ≤ 1) :
    (gammaCell a).real {x | A*t ≤ |x-a|} ≤ 2*exp (-(A*t^2)/8) := by
  let u := t/4
  have hp : 0 < u := by unfold u;positivity
  have h₀ : u ≤ 1/2 := by unfold u;linarith
  have h₁ := (measure_ge_le_exp_mul_mgf (μ := gammaCell a) (X := id)
    (a+4*A*u) hp.le (gammaCell_integrable_exp a (by linarith : u < 1))).trans
      (gamma_cell_chernoff_le a ha h₀)
  have h₂ := (measure_le_le_exp_mul_mgf (μ := gammaCell a) (X := id)
    (a+4*A*(-u)) (neg_nonpos.mpr hp.le) (gammaCell_integrable_exp a (by linarith : -u < 1))).trans
      (gamma_cell_chernoff_le a ha (by linarith))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  · intro x hx
    change a+4*A*u ≤ x ∨ x ≤ a+4*A*(-u)
    change A*t ≤ |x-a| at hx
    unfold u
    rcases le_total 0 (x-a) with h|h
    · rw [abs_of_nonneg h] at hx
      left;linarith
    rw [abs_of_nonpos h] at hx
    right;linarith
  rw [neg_sq,← two_mul,show -2*A*u^2 = -(A*t^2)/8 by unfold u;ring]

end NonparametricBayes
