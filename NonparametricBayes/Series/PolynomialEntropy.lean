/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.NuisanceCells

/-! # From the series and nuisance budgets to joint entropy
GV (2017), (10.26), (10.30), (10.32), p. 291. Uniform
control of the coefficient Lipschitz factors and polynomial
transfer suffice. The dimension of the nuisance is fixed.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes

def entropyFactor (q : ℕ) (k p B : ℝ) :=
  (k+1+p+4)*B + q*(log (3*(√(q:ℝ)+1))+1+p*B)

theorem series_entropy_budget_le {J q : ℕ} {a c k U M B v : ℝ} (hu : 3 ≤ U)
    (hj : 1 ≤ J) (hJ : (J:ℝ) ≤ U) (hm : 0 ≤ M) (hM : M ≤ U)
    (ha : 0 < a) (hc : 0 ≤ c) (hk : 0 ≤ k) (hv : 1 ≤ v)
    (hb : J*log U ≤ B*v) {D : ℝ} (hd : entropyFactor q k ((c+2)/a) B ≤ D) :
    (J+1:ℝ)*(binCount M (coefficientWidth a c k U):ℝ)^J*
      exp (nuisanceCost q v ((c+2)/a) U) ≤ exp (D*v) := by
  let p := (c+2)/a
  have hp : 0 ≤ p := by unfold p;positivity
  have hm' : 0 ≤ log (3*(√(q:ℝ)+1)) :=
    log_nonneg (by linarith [sqrt_nonneg (q:ℝ)])
  have hl : log U ≤ B*v := (le_mul_of_one_le_left (log_nonneg (by linarith))
    (show (1:ℝ) ≤ J by exact_mod_cast hj)).trans hb
  have hu' : log (3*(√(q:ℝ)+1))+v+p*log U ≤ (log (3*(√(q:ℝ)+1))+1+p*B)*v := by
    linarith [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hv hm']
  apply coefficientWidth_cost_le hu hj hJ ha hc hk hm hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hv))
  change (k+1+p+4)*J*log U + nuisanceCost q v p U ≤ entropyFactor q k p B*v
  unfold nuisanceCost entropyFactor
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ k+1+p+4),
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem series_statistical_diameter_le {j J n : ℕ} {a c k U ε C w z v : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hk : 0 ≤ k) (hC : 0 ≤ C) (hn : 0 < n)
    (hj : j ≤ J) (hJ : (J:ℝ) ≤ U) (h₁ : (n:ℝ) ≤ U) (h₂ : n/ε ≤ U) (hε : 0 < ε)
    (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hstat : v ≤ C*(n:ℝ)^c*(w^a+z^a))
    (hseries : w ≤ (j:ℝ)^k * (√(J:ℝ)*coefficientWidth a c k U))
    (hnuis : z ≤ functionWidth a c U) :
    v ≤ 2*C*ε/n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := hp.trans h₁
  have hd := coefficientWidth_pos (zero_lt_one.trans_le hu) a c k
  have h₃ : w ≤ functionWidth a c U := hseries.trans
    ((mul_le_mul_of_nonneg_right
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) hk) (by positivity)).trans
      (rpow_le_functionWidth hu hJ hk a c))
  have h₄ := mul_le_mul_of_nonneg_left
    (add_le_add (rpow_le_rpow hw h₃ ha.le) (rpow_le_rpow hz hnuis ha.le))
    (by positivity : 0 ≤ C*(n:ℝ)^c)
  have ht := mul_le_mul_of_nonneg_left (rpow_mul_functionWidth_le ha hc hn hε h₁ h₂) hC
  rw [mul_div_assoc]
  linarith

end NonparametricBayes
