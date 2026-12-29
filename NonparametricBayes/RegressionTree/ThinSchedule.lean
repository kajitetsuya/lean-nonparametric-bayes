/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ThinVariance
public import NonparametricBayes.Mixture.PowerLogRate

/-! # Compact support cannot pay the required variance price
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4, PDF p. 35. The variance prior has superexponentially
small mass at every rate with n times the fourth power tending
to zero, including the fixed smoothness-one rate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

attribute [local instance] isFiniteMeasure_base isProbabilityMeasure_variancePrior

/-- The rate `(log n / n) ^ (1/3)`. -/
def oneRate (n : ℕ) := (log n/n)^(1/3:ℝ)

theorem tendsto_oneRate_pow (M : ℝ) :
    Tendsto (fun n : ℕ => n * (M*oneRate n)^4) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (4/3:ℝ)
    (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero
  have he := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (M^4)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  change M^4*((log n)^(4/3:ℝ)/(n:ℝ)^(1/3:ℝ)) = _
  rw [oneRate,mul_pow,← rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*((4:ℕ):ℝ) = 4/3 by norm_num,div_rpow hl.le (by positivity),
    show (4/3:ℝ) = 1/3+1 by norm_num,rpow_add_one (by positivity : (n:ℝ) ≠ 0)]
  field_simp

theorem eventually_measure_variancePrior_nearOne_le {a b C : ℝ} (hab : a < b) (hc : 0 < C)
    {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hs : Tendsto (fun n : ℕ => n*(r n)^4) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, variancePrior a b (nearOne (r n)) ≤
      ENNReal.ofReal (exp (-(4*(n*C)))) := by
  let F := base a b univ / mass a b
  have ht : F ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) (mass_good_mem_Ioo hab).1.ne'
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal he) (Or.inr ht)
  rw [ENNReal.ofReal_zero,mul_zero] at hz
  filter_upwards [hs.eventually (gt_mem_nhds (by positivity : 0 < 1/(4*C+1))),
    hz.eventually (ge_mem_nhds zero_lt_one),hr] with n hn hu hv
  have hq : 4*(n*C)+n ≤ ((r n)^4)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity)).mp hn]
  refine (measure_variancePrior_nearOne_le hab hv).trans ?_
  have hw : ENNReal.ofReal (exp (-((r n)^4)⁻¹)) ≤
      ENNReal.ofReal (exp (-(4*(n*C))))*ENNReal.ofReal (exp (-(n:ℝ))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  rw [mul_div_assoc]
  refine (mul_le_mul' hw le_rfl).trans ?_
  rw [mul_assoc,mul_comm (ENNReal.ofReal (exp (-(n:ℝ))))]
  exact (mul_le_mul' le_rfl hu).trans_eq (mul_one _)

end NonparametricBayes.RegressionTree
