/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.HyperBias
public import NonparametricBayes.Coverage.PolishedCoverage

/-! # A search cap below the truth smoothness prevents the claimed failure
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. Every rough choice, including a data-dependent choice, covers with high probability after a fixed inflation. This gives an obstruction to reading (2.5) with a free upper endpoint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology

variable {k t z : Seq} {n a p B β M u U : ℝ} {K : ℕ}

def lowCost (B β M : ℝ) := 2*(rectPrice B β M+8*B)
def lowInflation (p B β M : ℝ) := √(32*lowCost B β M/noisePrice p B)

theorem lowCost_pos (hB : 0 < B) (hb : 0 < β) (hM : 0 ≤ M) :
    0 < lowCost B β M := by
  unfold lowCost rectPrice
  positivity

theorem lowInflation_pos (hB : 0 < B) (hb : 0 < β) (hM : 0 ≤ M) (p : ℝ) :
    0 < lowInflation p B β M :=
  sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (lowCost_pos hB hb hM)) (noisePrice_pos p hB))

theorem low_loss_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hM : 0 ≤ M) (ht : rectangle β M t) (ha : a ∈ Icc (0:ℝ) β)
    (hz : z ∈ balanced K) (he : (K:ℝ) ≤ effective a p n) :
    sequenceLoss (estimate k n a (readings k t n z)) t ≤
      ENNReal.ofReal (lowCost B β M*rateSq a p n) := by
  have hi := zero_lt_one.trans_le hn
  have hs : Summable fun i => bias k t n a i^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bias_sq_le h hi a t) (rect_summable ht hb)
  have hu := (tsum_sq_bias_le_rectPrice h hn hb hM ht ha.2).trans
    (mul_le_mul_of_nonneg_left (rate_mono h.1 hn ha.1 ha.2)
      (by unfold rectPrice;positivity))
  rw [sequenceLoss,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((loss_prefix_le h n a t z m).trans ?_)
  have hh := (hs.sum_le_tsum (Finset.range m) (fun _ _ => sq_nonneg _)).trans hu
  unfold lowCost
  linarith only [hh,sum_range_le_rateSq h hn ha.1 hz he m]

theorem low_inclusion_mem_region (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hM : 0 ≤ M) (ht : rectangle β M t) (ha : a ∈ Icc (0:ℝ) β)
    (hz : z ∈ balanced K) (he : 4 ≤ effective β p n)
    (hk : K ≤ halfBlock (effective β p n)) (hp : u ∈ Ioo (0:ℝ) 1)
    (hd : standard ℕ (balanced K)ᶜ < ENNReal.ofReal u) :
    t ∈ region k n a u (lowInflation p B β M) (readings k t n z) := by
  have hU := lowInflation_pos h.pos hb hM p
  rcases ha.1.eq_or_lt with hx|hx
  · rw [← hx,zero_region k n u hU]
    exact mem_univ _
  have ht' := dimension_anti hx.le h.1 hn ha.2
  have hk' := hk.trans (Nat.floor_mono
    (by gcongr : effective β p n/2 ≤ effective a p n/2))
  have hK : (K:ℝ) ≤ effective β p n := (Nat.cast_le.mpr hk : (K:ℝ) ≤ halfBlock (effective β p n)).trans
    ((half_size_bounds he).2.trans (by linarith))
  have hh := low_loss_le h hn hb hM ht ha hz (hK.trans ht')
  have hc := noisePrice_mul_rateSq_lt_cutoff h hn hx (he.trans ht') hp hd hk'
  have hc' := lowCost_pos h.pos hb hM
  have hg := noisePrice_pos p h.pos
  unfold region ball
  rw [mem_ofPred_eq,squaredRadius,ite_eq_left hx,← ENNReal.ofReal_mul (sq_nonneg _)]
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.le (sq_nonneg _))
  rw [lowInflation,sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp

end NonparametricBayes.AdaptiveCredibleBall
