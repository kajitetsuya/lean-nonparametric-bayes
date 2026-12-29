/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikePrice
public import NonparametricBayes.Coverage.AdaptiveInclusion

/-! # A selected dimension below the last spike
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The spike energy is proportional to the exponent of the selected model at the upper endpoint. At that endpoint the signal penalty remains small.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective freq)
variable {n A a : ℝ} {z : Seq}

def unitSpike := tolerance 1/80
def magnitude (n A : ℝ) := unitSpike*loadDim n A/n
def adverse (n A : ℝ) := spikeTruth (effective A 0 n) (magnitude n A)

theorem unitSpike_pos : 0 < unitSpike := div_pos (tolerance_pos le_rfl) (by norm_num)

theorem magnitude_pos (hn : 1 ≤ n) (ha : 1 ≤ A) : 0 < magnitude n A := by
  have hp := zero_lt_one.trans_le hn
  have hq := zero_lt_one.trans_le (one_le_degree (zero_le_one.trans ha) (le_refl (0:ℝ)))
  have hd := zero_lt_one.trans_le (dimension_range_bounds (zero_le_one.trans ha) le_rfl hn).1
  exact div_pos (mul_pos unitSpike_pos (mul_pos hq hd)) hp

theorem selected_dimension_lt (hn : 1 ≤ n) (ha : 1 ≤ A)
    (hd : 12 ≤ effective A 0 n) (hl : 4 ≤ log (effective A 0 n))
    (hz : z ∈ goodScore direct (adverse n A) n 0 1 A)
    (hm : maximizes direct n A (readings direct (adverse n A) n z) a) :
    effective a 0 n < 6/5*effective A 0 n := by
  let J := lastSite (effective A 0 n)+1
  have ht (i : ℕ) (hi : J ≤ i) : adverse n A i = 0 :=
    spikeTruth_eq_zero hd _ (show lastSite (effective A 0 n) < i from hi)
  have hp := zero_lt_one.trans_le hn
  refine dimension_penalty_lt hn ht hz (by linarith) hl hm ?_
  have hh := mul_le_mul_of_nonneg_left (penalty_le_two_mul hn ha (magnitude_pos hn ha) hd J) hp.le
  refine hh.trans_eq ?_
  rw [magnitude,unitSpike]
  field_simp
  ring

theorem one_le_of_selected (hn : 1 ≤ n) (ha : 2 ≤ A) (hd : 12 ≤ effective A 0 n)
    (hl : 4 ≤ log (effective A 0 n)) (hx : a ∈ Icc (0:ℝ) A)
    (he : effective a 0 n < 6/5*effective A 0 n) :
    1 ≤ a := by
  have hp := zero_lt_one.trans_le hn
  have hu := zero_lt_one.trans_le (dimension_range_bounds hx.1 le_rfl hn).1
  have hv : 0 < effective A 0 n := by linarith
  have hh := log_le_log hu he.le
  rw [log_mul (by norm_num) hv.ne'] at hh
  have hb := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/5)
  have h₁ := log_effective_eq_log hp hx.1 (le_refl (0:ℝ))
  have h₂ := log_effective_eq_log hp (hx.1.trans hx.2) (le_refl (0:ℝ))
  by_contra! h
  have ht := log_nonneg (dimension_range_bounds hx.1 le_rfl hn).1
  unfold degree at h₁ h₂
  nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ log (effective A 0 n) by linarith),
    mul_le_mul_of_nonneg_left h.le ht]

end NonparametricBayes.AdaptiveCredibleBall
