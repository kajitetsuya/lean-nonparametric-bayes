/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeBarrier
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The limiting one- and two-barrier probabilities
GV (2017), Corollary 12.4, p. 365. The same exponential envelope
controls every image number and every positive sample size.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

open BridgeLimit
open scoped Topology

def imageTerm (t : ℝ) (m j : ℕ) :=
  if j < 2*m then (-1:ℝ)^j*ratio m ((j+1)*barrier t m) else 0

theorem image_limit {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Tendsto (fun m => imageTerm t m j) atTop (𝓝 (alternatingTerm t j)) := by
  have he : Tendsto (fun m : ℕ =>
      (↑((j+1)*barrier t m:ℕ):ℝ)/√(2*(m:ℝ))) atTop (𝓝 ((j+1:ℝ)*t)) := by
    simpa only [Nat.cast_mul,Nat.cast_add_one,mul_div_assoc] using
      (barrier_limit ht).const_mul (j+1:ℝ)
  have hh := (ratio_limit he).const_mul ((-1:ℝ)^j)
  rw [mul_pow,← mul_assoc] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop j] with m hm
  rw [imageTerm,ite_eq_left (by omega)]

theorem image_envelope {t : ℝ} (ht : 0 < t) (m j : ℕ) :
    ‖imageTerm t m j‖ ≤ exp (-t^2)^j := by
  unfold imageTerm
  split
  · rename_i hj
    have hm : 0 < m := by omega
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (ratio_nonneg _ _),← exp_natCast_mul]
    refine (ratio_envelope m _).trans (exp_le_exp.mpr ?_)
    have h : t*√(2*(m:ℝ)) ≤ barrier t m := by
      rw [barrier,Nat.cast_add_one];exact (Nat.lt_floor_add_one _).le
    have h₁ := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,sq_sqrt (by positivity)] at h₁
    have h₂ : (j:ℝ) ≤ (j+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hh := mul_le_mul h₂ h₁ (by positivity) (sq_nonneg _)
    rw [Nat.cast_mul,Nat.cast_add_one,mul_pow,← neg_div,div_le_iff₀ (by positivity)]
    linarith
  rw [norm_zero];positivity

theorem one_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => hitRate (Iio (barrier t m:ℤ)) m) atTop (𝓝 (exp (-2*t^2))) := by
  simp_rw [one_reflection _ (barrier_positive t _)]
  exact ratio_limit (barrier_limit ht)

theorem two_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => hitRate (Ioo (-(barrier t m:ℤ)) (barrier t m)) m)
      atTop (𝓝 (kolmogorov t)) := by
  have hs := summable_geometric_of_lt_one (exp_pos (-t^2)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos ht)))
  have h := tendsto_tsum_of_dominated_convergence hs (image_limit ht)
    (.of_forall (image_envelope ht))
  refine (h.const_mul 2).congr fun m => ?_
  rw [two_reflection _ (barrier_positive t m),
    tsum_eq_sum (s := Finset.range (2*m)) (fun j hj => by
      simp [imageTerm,show ¬ j < 2*m by simpa using hj])]
  congr 1
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)

end NonparametricBayes.SignWalk
