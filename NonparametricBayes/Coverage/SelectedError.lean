/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.NoiseEstimate
public import NonparametricBayes.Coverage.PolishedBias

/-! # Loss of the empirical Bayes center at every maximizer
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Both terms are evaluated on the same observation noise. The bound on the error applies simultaneously over positive maximizers.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t z : Seq} {a p B n A ρ L : ℝ} {M K : ℕ}

theorem estimate_sub_eq_bias (h : mild k p B) (n a : ℝ) (t z : Seq) (i : ℕ) :
    estimate k n a (readings k t n z) i - t i =
      bias k t n a i + randomPart k z n a i := by
  rw [estimate,readings,bias,randomPart,add_div,mul_div_cancel_left₀ _ (h.ne_zero i)]
  ring

theorem loss_prefix_le (h : mild k p B) (n a : ℝ) (t z : Seq) (m : ℕ) :
    (∑ i ∈ Finset.range m, (t i-estimate k n a (readings k t n z) i)^2) ≤
      2*((∑ i ∈ Finset.range m, bias k t n a i^2)+
        ∑ i ∈ Finset.range m, randomPart k z n a i^2) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_sq_comm,estimate_sub_eq_bias h]
  nlinarith only [sq_nonneg (bias k t n a i-randomPart k z n a i)]

def lossPrice (ρ L B A : ℝ) := 2*(biasPrice ρ L B A+8*B)

theorem selected_error_le (h : mild k p B) (hn : 1 ≤ n)
    (hr : 2 ≤ ρ) (hl : 0 ≤ L) (ht : polished t ρ L M)
    (hz : z ∈ goodScore k t n p B A) (hu : z ∈ balanced K)
    (hm : maximizes k n A (readings k t n z) a) (ha : 0 < a)
    (he : ready (effective a p n) ρ M) (hk : (K:ℝ) ≤ effective a p n) :
    sequenceLoss (estimate k n a (readings k t n z)) t ≤
      ENNReal.ofReal (lossPrice ρ L B A*rateSq a p n) := by
  have hi := zero_lt_one.trans_le hn
  have hs : Summable fun i => bias k t n a i^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bias_sq_le h hi a t) ht.2.1
  have hb := tsum_sq_bias_le_biasPrice h hn hr hl ht hz hm ha he
  rw [sequenceLoss,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro m
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((loss_prefix_le h n a t z m).trans ?_)
  have hh := (hs.sum_le_tsum (Finset.range m) (fun _ _ => sq_nonneg _)).trans hb
  unfold lossPrice
  linarith only [hh,sum_range_le_rateSq h hn ha.le hu hk m]

theorem lossPrice_pos (hr : 2 ≤ ρ) (hl : 0 ≤ L) (hb : 1 ≤ B) (A : ℝ) :
    0 < lossPrice ρ L B A := by
  have hu := upper_pos hb
  have hp : 0 < ρ := by linarith
  have hB : 0 < B := by linarith
  unfold lossPrice biasPrice blockPrice
  positivity

end NonparametricBayes.AdaptiveCredibleBall
