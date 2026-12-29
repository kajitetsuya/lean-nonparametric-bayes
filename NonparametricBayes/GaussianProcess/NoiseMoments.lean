/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.MarginalNoise
public import NonparametricBayes.GaussianProcess.DiagonalFailure

/-! # Subexponential marginal noise and a failing design-loss rate
Rosa, arXiv:2512.20503v1, Theorem 1 with the marginal interpretation of Assumption 4.
Use one fixed working variance for all sample sizes and orders.
The true conditional laws have unbounded second moments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram
attribute [local instance] isProbabilityMeasure_design isMarkovKernel_exactPosterior
    isMarkovKernel_grouped isMarkovKernel_noises isProbabilityMeasure_sample

def budget := ∑' j, expBudget j
def working := 1+16*budget

theorem budget_nonneg : 0 ≤ budget :=
  tsum_nonneg fun i => mul_nonneg (mass_pos i).le (exp_pos _).le

theorem working_pos : 0 < working :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num) budget_nonneg)

theorem abs_pow_le_factorial (y : ℝ) (k : ℕ) :
    |y|^k ≤ (k.factorial:ℝ)*2^k*(exp ((1/2)*y)+exp ((-(1/2))*y)) := by
  have h := pow_div_factorial_le_exp (|y|/2) (by positivity) k
  have hh : exp (|y|/2) ≤ exp ((1/2)*y)+exp ((-(1/2))*y) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy,show y/2 = 1/2*y by ring]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hy,show -y/2 = -(1/2)*y by ring]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [div_pow] at h
  have he := (div_le_iff₀ (by positivity)).mp
    ((div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp (h.trans hh))
  linarith

theorem lintegral_compProd_design_le (k : ℕ) (hk : 2 ≤ k) :
    (∫⁻ z, ENNReal.ofReal (|z.2|^k) ∂(design ⊗ₘ exactPosterior inflation)) ≤
      ENNReal.ofReal (working/2*k.factorial*2^(k-2)) := by
  let L := design ⊗ₘ exactPosterior inflation
  let C : ℝ := k.factorial*2^k
  let F := fun a : ℝ => fun z : ℝ × ℝ => ENNReal.ofReal (exp (a*z.2))
  refine le_trans (b := ∫⁻ z, ENNReal.ofReal C*(F (1/2) z+F (-(1/2)) z) ∂L)
    (lintegral_mono fun z => ?_) ?_
  · unfold F C
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_pow_le_factorial _ _)
  unfold L F
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (by fun_prop),
    lintegral_compProd_design_eq _ (by norm_num),lintegral_compProd_design_eq _ (by norm_num)]
  have hc : 0 ≤ C := by unfold C;positivity
  change ENNReal.ofReal C * (ENNReal.ofReal budget + ENNReal.ofReal budget) ≤ _
  rw [← ENNReal.ofReal_add budget_nonneg budget_nonneg,← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  unfold C working
  rw [show (2:ℝ)^k = 2^(k-2)*4 by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,Nat.sub_add_cancel hk]]
  linarith [show 0 ≤ (k.factorial:ℝ)*2^(k-2) by positivity]

theorem eventually_le_marginal_failure :
    ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (3/64) ≤
      ∫⁻ z, grouped (m^4) working z (miss (m^4) mass)
        ∂(sample design (m^4) ⊗ₘ noises (m^4) inflation) :=
  eventually_le_diagonal_failure working_pos mass_pos (fun j => (inflation_pos j).le)
      (fun _ => le_rfl)

theorem eventually_le_reference_failure :
    ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (3/64) ≤
      ∫⁻ z, grouped (m^4) 1 z (miss (m^4) heavyLoss)
        ∂(sample design (m^4) ⊗ₘ noises (m^4) (fun _ => 1)) :=
  eventually_le_diagonal_failure zero_lt_one heavyLoss_pos (fun _ => zero_le_one)
    (fun _ => (mul_one _).symm.le)

end NonparametricBayes.RidgeRegression
