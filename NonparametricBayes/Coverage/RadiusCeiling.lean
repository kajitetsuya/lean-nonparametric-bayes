/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.TraceSplit
public import NonparametricBayes.Coverage.NoiseEstimate

/-! # A trace bound at every positive smoothness
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. A single upper radius constant works simultaneously above any fixed positive regularity. Only the posterior quantile uses the credibility level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective freq)
variable {k : Seq} {a n p B β u : ℝ}

def tracePrice (B β : ℝ) := 2*(B+1)+1/(2*β)
def radiusPrice (B β u : ℝ) := tracePrice B β/(1-u)

theorem tracePrice_pos (hb : 0 < B) (hβ : 0 < β) : 0 < tracePrice B β := by
  unfold tracePrice;positivity

theorem radiusPrice_pos (hb : 0 < B) (hβ : 0 < β) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 < radiusPrice B β u := div_pos (tracePrice_pos hb hβ) (sub_pos.mpr hu.2)

theorem tsum_variance_le_tracePrice (h : mild k p B) (hn : 1 ≤ n) (hβ : 0 < β) (ha : β ≤ a) :
    ∑' i, (variance k n a i:ℝ) ≤ tracePrice B β*rateSq a p n := by
  have hu := zero_lt_one.trans_le hn
  have hp := hβ.trans_le ha
  have hx := zero_lt_one.trans_le (dimension_range_bounds hp.le h.1 hn).1
  refine le_trans (tsum_le (dimension_range_bounds hp.le h.1 hn).1 hp h.pos.le zero_le_one
    (summable_variance k n hp) (fun i hi => ?_) (fun i _ => ?_)) ?_
  · have hh := variance_head_le h hu hp.le hi
    rw [rate_eq hp.le h.1 hu,← mul_div_assoc] at hh
    exact hh
  · rw [one_mul]
    exact variance_le k n a i
  rw [rate_eq hp.le h.1 hu]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (by linarith))) (by positivity)

theorem cutoff_le_radiusPrice (h : mild k p B) (hn : 1 ≤ n) (hβ : 0 < β)
    (ha : β ≤ a) (hu : u ∈ Ioo (0:ℝ) 1) :
    cutoff (variance k n a) u ≤ radiusPrice B β u*rateSq a p n := by
  refine cutoff_le (summable_variance _ _ (hβ.trans_le ha)) hu
    (mul_pos (radiusPrice_pos h.pos hβ hu) (rate_pos a p (zero_lt_one.trans_le hn))) ?_
  rw [radiusPrice,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hu.2).ne']
  exact tsum_variance_le_tracePrice h hn hβ ha

theorem rate_mono (hp : 0 ≤ p) (hn : 1 ≤ n) (hβ : 0 ≤ β) (ha : β ≤ a) :
    rateSq a p n ≤ rateSq β p n :=
  div_le_div_of_nonneg_right (rpow_le_rpow (zero_le_one.trans
    (dimension_range_bounds (hβ.trans ha) hp hn).1) (dimension_anti hβ hp hn ha)
      (by positivity)) (zero_le_one.trans hn)

end NonparametricBayes.AdaptiveCredibleBall
