/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PowerTailSum
public import NonparametricBayes.GaussianProcess.DesignBudget

/-! # Effective dimension under a one-sided spectral envelope
Rosa, arXiv:2512.20503v1, Theorem 1. A polynomial upper bound on the ordered spectrum
suffices. Small or zero eigenvalues are permitted. The approximation
step can use a different cutoff from this trace calculation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open HeavyTailedSeries
variable {N p D : ℝ} {s : ℕ → ℝ}

def cutoff (N p : ℝ) := ⌈N^p⌉₊

theorem cutoff_bounds (hN : 1 ≤ N) (hp : 0 < p) :
    0 < cutoff N p ∧ N^p ≤ cutoff N p ∧ (cutoff N p:ℝ) ≤ 2*N^p := by
  have he := one_le_rpow hN hp.le
  have h := Nat.le_ceil (N^p)
  have hh : 1 ≤ (cutoff N p:ℝ) := he.trans h
  refine ⟨by exact_mod_cast (show 0 < (cutoff N p:ℝ) by linarith),h,?_⟩
  unfold cutoff
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ N^p)]

theorem cutoff_envelope (hN : 1 ≤ N) (hp : 0 < p) (hd : 0 ≤ D)
    (he : ∀ j : ℕ, s j ≤ D*(j+1:ℝ)^(-(1/p):ℝ)) {j : ℕ} (hj : cutoff N p ≤ j) :
    s j ≤ D/N := by
  have hn := zero_lt_one.trans_le hN
  have hu : N^p ≤ (j:ℝ)+1 := (cutoff_bounds hN hp).2.1.trans
    ((Nat.cast_le.mpr hj).trans (by linarith))
  refine (he j).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by positivity) hu (by have := one_div_pos.mpr hp;linarith :
      -(1/p:ℝ) ≤ 0)) hd).trans_eq ?_)
  rw [← rpow_mul hn.le,show p * -(1/p) = -1 by field_simp,rpow_neg_one,div_eq_mul_inv]

def tail (s : ℕ → ℝ) (k : ℕ) := ∑' i : ℕ, if k ≤ i then ENNReal.ofReal (s i) else 0

theorem cutoff_tail (hN : 1 ≤ N) (hp : p ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ D)
    (he : ∀ j : ℕ, s j ≤ D*(j+1:ℝ)^(-(1/p):ℝ)) :
    tail s (cutoff N p) ≤ ENNReal.ofReal (D/(1/p-1)*N^(p-1)) := by
  let a := 1/p-1
  have ha : 0 < a := sub_pos.mpr ((lt_div_iff₀ hp.1).mpr (by linarith [hp.2]))
  have hn := zero_lt_one.trans_le hN
  let k := cutoff N p
  let w := fun i : ℕ => if k ≤ i then ENNReal.ofReal (((i:ℝ)+1)^(-a-1)) else 0
  have hh := power_tail_sum ha k (cutoff_bounds hN hp.1).1 w
    (fun i hi => by simp [w,not_le.mpr hi]) (fun i hi => by simp [w,hi])
  refine le_trans (b := ENNReal.ofReal D * ∑' i, w i) ?_ ((mul_le_mul' le_rfl hh).trans ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro i
    beta_reduce
    by_cases h : k ≤ i
    · unfold w
      rw [ite_eq_left h,ite_eq_left h,← ENNReal.ofReal_mul hd,
        show -a-1 = -(1/p) by unfold a;ring]
      exact ENNReal.ofReal_le_ofReal (he i)
    change (if k ≤ i then ENNReal.ofReal (s i) else 0) ≤ _
    simp [w,h]
  rw [← ENNReal.ofReal_mul hd]
  apply ENNReal.ofReal_le_ofReal
  have hm := rpow_le_rpow_of_nonpos (by have := hp.1;positivity)
    (cutoff_bounds hN hp.1).2.1 (neg_nonpos.mpr ha.le)
  have hh' : p * -a = p-1 := by
    have := hp.1
    unfold a;field_simp;ring
  rw [← rpow_mul hn.le,hh'] at hm
  change D*((k:ℝ)^(-a)/a) ≤ D/a*N^(p-1)
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hd) ha.le

end NonparametricBayes.RidgeRegression
