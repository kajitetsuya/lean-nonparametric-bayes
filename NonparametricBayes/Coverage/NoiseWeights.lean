/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.NoisePrefixes

/-! # Envelope sums on a fixed noise path
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Weighted partial summation needs the empirical second-moment bound only after the flat part of the weight sequence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset
variable {K : ℕ} {z w : Seq} {N : ℝ}

theorem weighted_prefix_le (hz : z ∈ balanced K) (hw : Antitone w)
    (hf : ∀ i < K, w i = w 0) (m : ℕ) :
    ∑ i ∈ range m, w i*z i^2 ≤
      2*(∑ i ∈ range m, w i) + w m*(sums z m-2*m) := by
  induction m with
  | zero => simp [sums]
  | succ m ih =>
    have hh : w m*(sums z (m+1)-2*(↑(m+1:ℕ):ℝ)) ≤
        w (m+1)*(sums z (m+1)-2*(↑(m+1:ℕ):ℝ)) := by
      rcases le_or_gt K (m+1) with h|h
      · refine mul_le_mul_of_nonpos_right (hw (Nat.le_succ m)) ?_
        linarith [(hz (m+1) h).2, Nat.cast_nonneg (α := ℝ) (m+1)]
      rw [hf _ h,hf m (by omega)]
    unfold sums at *
    rw [sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_succ]
    rw [sum_range_succ,Nat.cast_succ] at hh
    linarith only [ih,hh]

theorem decay_anti (hN : 1 ≤ N) : Antitone (decay N) := by
  intro i j hij
  have hi := zero_lt_one.trans_le (freq_ge i)
  have hu : freq i ≤ freq j := by unfold freq;gcongr
  have hn := zero_lt_one.trans_le hN
  by_cases h : freq i ≤ N
  · rw [show decay N i = 1 by unfold decay;rw [ite_eq_left h]]
    exact (decay_mem_Ioc_zero hN j).2
  have h' : ¬freq j ≤ N := fun he => h (hu.trans he)
  rw [decay,decay,ite_eq_right h',ite_eq_right h]
  exact rpow_le_rpow (div_nonneg hn.le (hi.le.trans hu))
    (div_le_div_of_nonneg_left hn.le hi hu) (by norm_num)

theorem noise_decay_le (hN : 1 ≤ N) (hK : (K:ℝ) ≤ N) (hz : z ∈ balanced K) (m : ℕ) :
    ∑ i ∈ range m, decay N i*z i^2 ≤ 8*N := by
  have hf (i) (hi : i < K) : decay N i = decay N 0 := by
    have hx : freq i ≤ N := (show freq i ≤ K by unfold freq;exact_mod_cast hi).trans hK
    simp [decay,hx,show freq 0 ≤ N by simpa [freq] using hN]
  have hp (i : ℕ) := (decay_mem_Ioc_zero hN i).1.le
  let r := max m K
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left m K))
    (fun i _ _ => mul_nonneg (hp _) (sq_nonneg _))).trans ?_
  have ht := weighted_prefix_le hz (decay_anti hN) hf r
  have hh : sums z r-2*r ≤ 0 := by
    linarith [(hz r (le_max_right m K)).2,Nat.cast_nonneg (α := ℝ) r]
  exact ht.trans (by linarith [decay_sum_le hN r,mul_nonpos_of_nonneg_of_nonpos (hp r) hh])

end NonparametricBayes.AdaptiveCredibleBall
