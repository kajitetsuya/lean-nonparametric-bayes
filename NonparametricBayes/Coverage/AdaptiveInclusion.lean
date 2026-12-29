/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SelectedError
public import NonparametricBayes.Coverage.RadiusFloor

/-! # A sufficient deterministic inflation at the selected smoothness
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. This pathwise statement includes the zero-radius-parameter convention and is simultaneous over all maximizing choices.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise

variable {k t z : Seq} {a p B n A ρ L U u : ℝ} {M K : ℕ}

/-- An inflation factor that suffices for the credible ball at the selected smoothness to cover a
polished-tail truth. -/
def sufficient (p B ρ L A : ℝ) :=
  √(32*lossPrice ρ L B A/noisePrice p B)

theorem sufficient_pos (hr : 2 ≤ ρ) (hl : 0 ≤ L) (hb : 1 ≤ B) (p A : ℝ) :
    0 < sufficient p B ρ L A :=
  sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (lossPrice_pos hr hl hb A))
    (noisePrice_pos p (zero_lt_one.trans_le hb)))

theorem ready_mono {N T : ℝ} (he : ready N ρ M) (h : N ≤ T) : ready T ρ M :=
  ⟨he.1.trans h,he.2.1.trans (log_le_log (by linarith [he.1]) h),
    he.2.2.1.trans h,he.2.2.2.trans h⟩

theorem adaptive_inclusion_mem_region (h : mild k p B) (hn : 1 ≤ n)
    (hr : 2 ≤ ρ) (hl : 0 ≤ L) (ht : polished t ρ L M)
    (hz : z ∈ goodScore k t n p B A) (hu : z ∈ balanced K)
    (hm : maximizes k n A (readings k t n z) a)
    (he : ready (effective A p n) ρ M) (hk : K ≤ halfBlock (effective A p n))
    (hp : u ∈ Ioo (0:ℝ) 1) (hd : standard ℕ (balanced K)ᶜ < ENNReal.ofReal u)
    (hU : sufficient p B ρ L A ≤ U) :
    t ∈ region k n a u U (readings k t n z) := by
  have hs := sufficient_pos hr hl h.2.1 p A
  rcases hm.1.1.eq_or_lt with ha|ha
  · rw [← ha,zero_region k n u (hs.trans_le hU)]
    exact mem_univ _
  have hx := dimension_anti ha.le h.1 hn hm.1.2
  have hf := ready_mono he hx
  have h₁ : K ≤ halfBlock (effective a p n) :=
    hk.trans (Nat.floor_mono (by gcongr : effective A p n/2 ≤ effective a p n/2))
  have h₂ : (K:ℝ) ≤ effective a p n :=
    (Nat.cast_le.mpr h₁).trans ((half_size_bounds hf.1).2.trans (by linarith [hf.1]))
  have hb := selected_error_le h hn hr hl ht hz hu hm ha hf h₂
  have hc := noisePrice_mul_rateSq_lt_cutoff h hn ha hf.1 hp hd h₁
  have ht' := noisePrice_pos p h.pos
  have hl' := lossPrice_pos hr hl h.2.1 A
  have hw := rate_pos a p (zero_lt_one.trans_le hn)
  have hd' := pow_le_pow_left₀ hs.le hU 2
  rw [sufficient,sq_sqrt (by positivity)] at hd'
  unfold region ball
  rw [mem_ofPred_eq]
  rw [squaredRadius,ite_eq_left ha,← ENNReal.ofReal_mul (sq_nonneg _)]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.le (sq_nonneg U))
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht').mp hd') hw.le]

end NonparametricBayes.AdaptiveCredibleBall
