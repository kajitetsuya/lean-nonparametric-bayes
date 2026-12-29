/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SignalScore

/-! # A single score event for the whole search
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorems 3.1 and 3.6, PDF pp. 7–8 and 12. The inequalities use arbitrary finite lower bounds or a common upper bound on all partial sums of the signal term.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise Finset
open scoped Topology
variable {k t z : Seq} {p B n a A : ℝ}

def tolerance (B : ℝ) := (1/(1+B))^2/16

def goodScore (k t : Seq) (n p B A : ℝ) :=
  {z | regularData k n (readings k t n z)} ∩
    (smallPaths (noisy k n p false (signal k t n)) A (tolerance B) ∩
      smallPaths (noisy k n p true (signal k t n)) A (tolerance B))

theorem tolerance_pos (hB : 1 ≤ B) : 0 < tolerance B := by
  have := zero_lt_one.trans_le hB
  unfold tolerance;positivity

theorem measure_standard_le (h : mild k p B) (hn : 1 ≤ n) (hA : 0 ≤ A)
    (ht : Summable fun i => t i^2) :
    standard ℕ (goodScore k t n p B A)ᶜ ≤ 2*errorProb B n p A (tolerance B) := by
  have hi := zero_lt_one.trans_le hn
  have hh := measure_standard_le_errorProb h hn hA
  rw [two_mul]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add (hh false (signal k t n) (tolerance_pos h.2.1))
      (hh true (signal k t n) (tolerance_pos h.2.1))))
  filter_upwards [ae_regularData_readings h.bound_le hi ht] with z hz h₀
  exact not_and_or.mp (fun h' => h₀ ⟨hz,h'⟩)

theorem score_le_price (h : mild k p B) (hn : 1 ≤ n) (ha : a ∈ Icc (0:ℝ) A)
    (hz : z ∈ goodScore k t n p B A) (hl : 1 ≤ log (effective a p n)) (m : ℕ) :
    score k n (readings k t n z) a ≤
      8*price B*effective a p n*log (effective a p n) - infoSum k t n a m/4 +
        effective a p n*tolerance B := by
  have hi := zero_lt_one.trans_le hn
  have hp : 0 < effective a p n := by unfold effective;positivity
  refine le_of_tendsto_of_frequently ((tendstoUniformlyOn_score_uniform hi hz.1).tendsto_at ha.1) ?_
  have he := hz.2.1
  unfold smallPaths at he
  refine (Filter.Frequently.and_eventually he (eventually_ge_atTop m)).mono fun j hj => ?_
  have hx := mul_le_mul_of_nonneg_left (abs_lt.mp (hj.1 a ha)).1.le hp.le
  linarith only [hx,prefixSum_le h hi t z a j,info_mono h hi t a hj.2,
    deterministic_le h hn ha.1 j hl]

theorem effective_le_score (h : mild k p B) (hn : 1 ≤ n) (ha : a ∈ Icc (0:ℝ) A)
    (hz : z ∈ goodScore k t n p B A) (he : 4 ≤ effective a p n)
    {D : ℝ} (hd : ∀ m, infoSum k t n a m ≤ D) :
    effective a p n/4 * (log (effective a p n)/2 * (1/(1+B))^2) - 3*D -
        effective a p n*tolerance B ≤ score k n (readings k t n z) a := by
  have hi := zero_lt_one.trans_le hn
  refine ge_of_tendsto_of_frequently ((tendstoUniformlyOn_score_uniform hi hz.1).tendsto_at ha.1) ?_
  have hu := hz.2.2
  unfold smallPaths at hu
  refine (Filter.Frequently.and_eventually hu
    (eventually_ge_atTop (2*halfBlock (effective a p n)))).mono fun j hj => ?_
  have hx := mul_le_mul_of_nonneg_left (abs_lt.mp (hj.1 a ha)).2.le
    (by linarith : 0 ≤ effective a p n)
  linarith only
      [hx,sum_range_le_prefixSum h hi t z a j,hd j,effective_le_sum_range h hn ha.1 he hj.2]

end NonparametricBayes.AdaptiveCredibleBall
