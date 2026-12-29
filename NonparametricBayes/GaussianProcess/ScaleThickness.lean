/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RegressionRisk

/-! # Lower scale mass including endpoints
GV (2017), §11.3.3, pp. 322–323. Use a lower bound on
measures, allowing additional atoms or a singular component.
The log-resolution charge pays both the scale witness and
the scale cover. The bounds also apply to triangular priors.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem exists_scale_inner_interval_le {s a b r : ℝ} (hs : s ∈ Icc a b)
    (hr : 0 < r) (hu : r ≤ b-a) :
    ∃ x : ℝ, Ioo x (x+r/2) ⊆ Icc a b ∩ ball s r := by
  by_cases hx : s+r/2 ≤ b
  · refine ⟨s,fun y hy => ⟨⟨hs.1.trans hy.1.le,hy.2.le.trans hx⟩,?_⟩⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  refine ⟨s-r/2,fun y hy => ?_⟩
  rw [mem_inter_iff,mem_Icc,mem_ball,Real.dist_eq,abs_lt]
  exact ⟨⟨by linarith [hy.1],by linarith [hy.2,hs.2]⟩,
    by linarith [hy.1],by linarith [hy.2]⟩

theorem scale_thickness_le {ν : Measure ℝ} {s a b r k : ℝ} (hs : s ∈ Icc a b)
    (hk : 0 < k) (hν : ENNReal.ofReal k • volume.restrict (Icc a b) ≤ ν)
    (hr : 0 < r) (hu : r ≤ b-a) :
    ENNReal.ofReal (k/2*r) ≤ ν (Icc a b ∩ ball s r) := by
  obtain ⟨x,hx⟩ := exists_scale_inner_interval_le hs hr hu
  refine le_trans ?_ ((hν (Ioo x (x+r/2))).trans (measure_mono hx))
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (hx.trans inter_subset_left),Real.volume_Ioo,
    ← ENNReal.ofReal_mul hk.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem binCount_le_exp {b r t L D : ℝ} (hb : 0 ≤ b)
    (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) (hc : log (2*b+1) ≤ t)
    (hl : -log r ≤ L*t) (hd : L+1 ≤ D) :
    (binCount b r:ℝ) ≤ exp (D*t) := by
  refine (binCount_le hb hr).trans ?_
  have hh : 2*b/r+1 ≤ (2*b+1)/r := by
    rw [add_div]
    exact add_le_add le_rfl ((one_le_div hr).mpr hu)
  refine hh.trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_div (by positivity) hr.ne']
  linarith [mul_le_mul_of_nonneg_right hd ht]

theorem scale_witness_exponent_le {r t L D c p : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hc : 0 < c) (hp : 0 ≤ p) (hk : -log c ≤ t)
    (hl : -log r ≤ L*t) (hd : 2*(1+p*L) ≤ D) :
    exp (-(D*t/2)) ≤ c*r^p := by
  rw [← le_log_iff_exp_le (by positivity),log_mul hc.ne' (by positivity),log_rpow hr]
  linarith [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_right hd ht]

def RegressionCosts (a b L p D : ℝ) : Prop :=
  2 ≤ D ∧ L+1 ≤ D ∧ 2*(1+p*L) ≤ D ∧ 5*scaleCost a b ≤ D ∧ 40 ≤ a^2*D

theorem regression_costs_exist {a : ℝ} (ha : 0 < a) (b L p : ℝ) :
    ∃ D, RegressionCosts a b L p D := by
  let D := max 2 (max (L+1) (max (2*(1+p*L)) (max (5*scaleCost a b) (40/a^2))))
  have hh : 40/a^2 ≤ D := by
    unfold D
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  refine ⟨D,le_max_left _ _,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),?_⟩
  rwa [mul_comm,← div_le_iff₀ (sq_pos_of_pos ha)]

end NonparametricBayes
