/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ResolutionScale

/-! # Logarithmic cost of resolving a polynomial series
GV (2017), Theorem 10.21, p. 291. The exponent of the
coordinate resolution enters only as a multiplicative constant
in the bound on logarithmic covering numbers.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes

variable {U a c k M h v : ℝ} {J : ℕ}

theorem binCount_le_rpow {p : ℝ} (hu : 3 ≤ U) (hp : 0 ≤ p)
    (hm : 0 ≤ M) (hM : M ≤ U) :
    (binCount M (U^(-p)):ℝ) ≤ U^(p+2) := by
  have hu' : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have ht := one_le_rpow hu' hp
  refine (binCount_le hm (by positivity)).trans ?_
  rw [rpow_neg h₀.le,div_inv_eq_mul,rpow_add h₀,rpow_two]
  have hv : 1 ≤ U*U^p := one_le_mul_of_one_le_of_one_le hu' ht
  have hh := mul_le_mul_of_nonneg_right hu (show 0 ≤ U*U^p by positivity)
  linarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ U^p by positivity)]

theorem series_cells_cost_le {p : ℝ} (hu : 3 ≤ U) (hj : 1 ≤ J) (hJ : (J:ℝ) ≤ U)
    (hp : 0 ≤ p) (hm : 0 ≤ M) (hM : M ≤ U)
    (hc : (p+4)*J*log U + h ≤ v) :
    (J+1:ℝ)*(binCount M (U^(-p)):ℝ)^J*exp h ≤ exp v := by
  have hu' : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have hl := log_nonneg hu'
  have hn : (1:ℝ) ≤ J := by exact_mod_cast hj
  have he : (J+1:ℝ) ≤ U^2 := by nlinarith
  calc
    _ ≤ U^2*(U^(p+2))^J*exp h := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul he
        (pow_le_pow_left₀ (by positivity) (binCount_le_rpow hu hp hm hM) _)
        (by positivity) (by positivity)) (exp_pos _).le
    _ ≤ _ := by
      rw [← rpow_mul_natCast h₀.le,rpow_def_of_pos h₀,
        show U^2 = exp (log U*2) by rw [mul_two,exp_add,exp_log h₀,sq],
        ← exp_add,← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hn hl]

theorem coefficientWidth_cost_le (hu : 3 ≤ U) (hj : 1 ≤ J) (hJ : (J:ℝ) ≤ U)
    (ha : 0 < a) (hc : 0 ≤ c) (hk : 0 ≤ k) (hm : 0 ≤ M) (hM : M ≤ U)
    (hv : (k+1+(c+2)/a+4)*J*log U + h ≤ v) :
    (J+1:ℝ)*(binCount M (coefficientWidth a c k U):ℝ)^J*exp h ≤ exp v := by
  have h₀ : 0 < U := by linarith
  rw [coefficientWidth,functionWidth,← rpow_add h₀,← neg_add]
  exact series_cells_cost_le hu hj hJ (by positivity) hm hM hv

end NonparametricBayes
