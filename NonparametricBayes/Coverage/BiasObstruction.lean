/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LowCoverage

/-! # A necessary inequality for coverage above a threshold
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The selected smoothness may be arbitrarily large. The sampling noise is compared at a lower threshold using the same Gaussian innovations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
variable {k t z : Seq} {p B β n a b L u : ℝ} {K m : ℕ}

theorem sq_randomPart_anti (h : mild k p B) (hn : 0 < n) (z : Seq) (i : ℕ) :
    Antitone fun a => randomPart k z n a i^2 := by
  intro a b hab
  change randomPart k z n b i^2 ≤ randomPart k z n a i^2
  rw [randomPart,randomPart,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (h.multiplier_mem_Ioc_zero hn b i).1.le (multiplier_anti h hn i hab) 2) (sq_nonneg _)

theorem bias_prefix_le (h : mild k p B) (n a : ℝ) (t z : Seq) (m : ℕ) :
    (∑ i ∈ Finset.range m, bias k t n a i^2) ≤ 2*((∑ i ∈ Finset.range m,
      (t i-estimate k n a (readings k t n z) i)^2)+
        ∑ i ∈ Finset.range m, randomPart k z n a i^2) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_sq_comm,estimate_sub_eq_bias h]
  nlinarith only [sq_nonneg (bias k t n a i+2*randomPart k z n a i)]

theorem inclusion_loss_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β) (hl : β ≤ a)
    (hu : u ∈ Ioo (0:ℝ) 1) (hi : t ∈ region k n a u L (readings k t n z)) (m : ℕ) :
    ∑ i ∈ Finset.range m, (t i-estimate k n a (readings k t n z) i)^2 ≤
      L^2*(radiusPrice B β u * rateSq a p n) := by
  have ht := (sum_le_tsum
    (f := fun i => ENNReal.ofReal ((t i-estimate k n a (readings k t n z) i)^2))
    (Finset.range m)).trans hi
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),squaredRadius,
    ite_eq_left (hb.trans_le hl)] at ht
  have hh :=
      ht.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (cutoff_le_radiusPrice h hn hb hl hu)))
  rw [← ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_le_ofReal_iff (by
    have := radiusPrice_pos h.pos hb hu
    have := rate_pos a p (zero_lt_one.trans_le hn)
    positivity)] at hh
  exact hh

theorem necessary_bias_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hl : β ≤ b) (ha : b ≤ a) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ balanced K) (he : (K:ℝ) ≤ effective b p n)
    (hi : t ∈ region k n a u L (readings k t n z)) (m : ℕ) :
    ∑ i ∈ Finset.range m, bias k t n a i^2 ≤
      2*(L^2*radiusPrice B β u + 8*B)*rateSq b p n := by
  have hp := zero_lt_one.trans_le hn
  have ht := (Finset.sum_le_sum (s := Finset.range m) (fun i _ =>
    sq_randomPart_anti h hp z i ha)).trans (sum_range_le_rateSq h hn (hb.le.trans hl) hz he m)
  have hx := inclusion_loss_le h hn hb (hl.trans ha) hu hi m
  have hr := mul_le_mul_of_nonneg_left (rate_mono h.1 hn (hb.le.trans hl) ha)
    (mul_nonneg (sq_nonneg L) (radiusPrice_pos h.pos hb hu).le)
  linarith only [bias_prefix_le h n a t z m,ht,hx,hr]

end NonparametricBayes.AdaptiveCredibleBall
