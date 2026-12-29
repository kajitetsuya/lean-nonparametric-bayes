/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CappedSpike

/-! # A tail bound for the polished example
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The last spike contributes at most W. The reciprocal-square head contributes at most twice W times the dimension divided by the starting frequency.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (freq freq_ge)
open Finset

variable {d W : ℝ} {m : ℕ}

theorem sq_spikeTruth_le_prior (hd : 12 ≤ d) (hw : 0 < W) (i : ℕ) :
    spikeTruth d W i ^ 2 ≤ W*d*(prior (1/2) i:ℝ)+(if i = lastSite d then W else 0) := by
  have hp : 0 < d := by linarith
  rw [sq_spikeTruth_eq_spikeHead hd hw,prior_coe,show -(1+2*(1/2:ℝ)) = -2 by norm_num,
    rpow_neg (zero_le_one.trans (freq_ge i)),rpow_two,← div_eq_mul_inv]
  refine add_le_add ?_ le_rfl
  unfold spikeHead
  split
  · exact le_rfl
  positivity

theorem tsum_sq_spikeTruth_le (hd : 12 ≤ d) (hw : 0 < W) (hm : 2 ≤ m) :
    ∑' j : ℕ, spikeTruth d W (m-1+j)^2 ≤ 2*W*d/m+W := by
  let J := m-1
  have hj : 0 < J := by unfold J;omega
  have hp : 0 < d := by linarith
  have ht : Summable (fun i : ℕ => spikeTruth d W (J+i)^2) :=
    (summable_sq_spikeTruth hd W).comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hs : Summable (fun i : ℕ => (prior (1/2) (J+i):ℝ)) :=
    (summable_prior (by norm_num : (0:ℝ) < 1/2)).comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hu := power_tail_le hj (by norm_num : (0:ℝ) < 1/2)
  rw [show -2*(1/2:ℝ) = -1 by norm_num,show 2*(1/2:ℝ) = 1 by norm_num,div_one,rpow_neg_one] at hu
  let f := fun i : ℕ => if i = lastSite d-J then W else 0
  have hf : HasSum f W := hasSum_ite_eq (lastSite d-J) W
  have he (i : ℕ) : spikeTruth d W (J+i)^2 ≤ W*d*(prior (1/2) (J+i):ℝ)+f i := by
    refine (sq_spikeTruth_le_prior hd hw _).trans (add_le_add le_rfl ?_)
    unfold f
    split_ifs <;> first | exact le_rfl | exact hw.le | omega
  have hh := ht.tsum_le_tsum he ((hs.mul_left (W*d)).add hf.summable)
  rw [(hs.mul_left _).tsum_add hf.summable,tsum_mul_left,hf.tsum_eq] at hh
  refine hh.trans (add_le_add ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_) le_rfl)
  have hl : (m:ℝ) ≤ 2*J := by exact_mod_cast (show m ≤ 2*J by unfold J;omega)
  have hu' : 0 < m := by omega
  field_simp
  linarith only [hl]

end NonparametricBayes.AdaptiveCredibleBall
