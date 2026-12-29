/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikeSeparation
public import NonparametricBayes.Coverage.SurvivingBlock

/-! # Exclusion for bounded inflation on high-cap rows
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The polished truth in each row may depend on precision because the theorem takes an infimum over the class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective freq)
open WhiteNoise (standard)
variable {n A a u L : ℝ} {z : Seq} {K : ℕ}

theorem magnitude_div_le_sq_bias (hn : 1 ≤ n) (ha : 2 ≤ A) (hd : 12 ≤ effective A 0 n)
    (hb : 1 ≤ a) (he : effective a 0 n < 6/5*effective A 0 n) :
    magnitude n A/4 ≤ bias direct (adverse n A) n a (lastSite (effective A 0 n))^2 := by
  have hu := (site_bounds hd).1
  have hx := le_residual direct_mild hn (zero_lt_one.trans_le hb) le_rfl
    (show effective a 0 n ≤ freq (lastSite (effective A 0 n)) by linarith)
  have hw := magnitude_pos hn (show 1 ≤ A by linarith)
  rw [bias,mul_pow,neg_sq,adverse,sq_spikeTruth_eq hd hw]
  have hh := pow_le_pow_left₀ (by norm_num) hx 2
  nlinarith only [mul_le_mul_of_nonneg_right hh hw.le]

theorem adverse_notMem_region (hn : 1 ≤ n) (ha : 2 ≤ A) (hd : 12 ≤ effective A 0 n)
    (hl : 4 ≤ log (effective A 0 n))
    (hz : z ∈ goodScore direct (adverse n A) n 0 1 A)
    (hm : maximizes direct n A (readings direct (adverse n A) n z) a)
    (hu : u ∈ Ioo (0:ℝ) 1) (ht : z ∈ balanced K) (hk : (K:ℝ) ≤ effective A 0 n)
    (hL : 10*(L^2*radiusPrice 1 1 u+8) < unitSpike*degree A 0) :
    adverse n A ∉ region direct n a u L (readings direct (adverse n A) n z) := by
  have he := selected_dimension_lt hn (by linarith) hd hl hz hm
  have hb := one_le_of_selected hn ha hd hl hm.1 he
  have hx := hk.trans (dimension_anti hm.1.1 le_rfl hn hm.1.2)
  intro hi
  let j := lastSite (effective A 0 n)
  have hh := necessary_bias_le direct_mild hn (β := 1) zero_lt_one hb le_rfl hu ht hx hi (j+1)
  have ht' := (magnitude_div_le_sq_bias hn ha hd hb he).trans
    ((Finset.single_le_sum (f := fun i => bias direct (adverse n A) n a i^2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans hh)
  simp only [rateSq,mul_zero,add_zero,rpow_one,mul_one,magnitude,loadDim] at ht'
  have hp := zero_lt_one.trans_le hn
  have hq := radiusPrice_pos one_pos one_pos hu
  have hf : 0 < L^2*radiusPrice 1 1 u+8 := by positivity
  field_simp at ht'
  linarith only [ht',mul_lt_mul_of_pos_right hL (show 0 < effective A 0 n by linarith),
    mul_lt_mul_of_pos_left he hf,mul_pos hf (show 0 < effective A 0 n by linarith)]

end NonparametricBayes.AdaptiveCredibleBall
