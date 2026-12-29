/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.VarianceProfile

/-! # A lower credible radius at every effective resolution
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. A single Gaussian prefix event suffices for the lower bound at all smoothness levels. This is a deterministic statement about quantiles.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
open HeavyTailedSeries (effective)
variable {k z : Seq} {a n p B u : ℝ} {K : ℕ}

theorem ofReal_noisePrice_le_energy (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a)
    (he : 4 ≤ effective a p n) (hz : z ∈ balanced K)
    (hK : K ≤ halfBlock (effective a p n)) :
    ENNReal.ofReal (noisePrice p B*rateSq a p n/16) ≤ energy (variance k n a) z := by
  let N := effective a p n
  let J := halfBlock N
  let c := noisePrice p B*(rateSq a p n/N)
  have hi := zero_lt_one.trans_le hn
  have hp : 0 < N := by unfold N;linarith
  have hb := noisePrice_pos p h.pos
  have hr : 0 < rateSq a p n := by unfold rateSq effective;positivity
  have hc : 0 < c := by unfold c;positivity
  have hh : noisePrice p B*rateSq a p n/16 ≤
      ∑ i ∈ Finset.Ico J (2*J), c*z i^2 := by
    rw [← Finset.mul_sum]
    have hj : N/16 ≤ ∑ i ∈ Finset.Ico J (2*J), z i^2 := by
      exact le_trans (show N/16 ≤ (J:ℝ)/4 by
        unfold J N;linarith [(half_size_bounds he).1]) (le_balanced_block hz hK)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hc.le)
    unfold c
    apply le_of_eq
    field_simp
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine le_trans (Finset.sum_le_sum fun i hi' => ?_) (sum_le_tsum (Finset.Ico J (2*J)))
  obtain ⟨hl,hu,_⟩ := block_frequency he hi'
  exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (noisePrice_mul_rateSq_le_variance h hi ha hu hl)
    (sq_nonneg _))

theorem noisePrice_mul_rateSq_lt_cutoff (h : mild k p B) (hn : 1 ≤ n) (ha : 0 < a)
    (he : 4 ≤ effective a p n) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : standard ℕ (balanced K)ᶜ < ENNReal.ofReal u)
    (hK : K ≤ halfBlock (effective a p n)) :
    noisePrice p B*rateSq a p n/32 < cutoff (variance k n a) u := by
  have hi := zero_lt_one.trans_le hn
  have hb := noisePrice_pos p h.pos
  have hr : 0 < rateSq a p n := by unfold rateSq effective;positivity
  refine lt_cutoff (summable_variance k n ha) hu (by positivity)
      (lt_of_le_of_lt (measure_mono ?_) hz)
  intro z h₁ h₂
  have hh := (ofReal_noisePrice_le_energy h hn ha.le he h₂ hK).trans h₁
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  nlinarith

end NonparametricBayes.AdaptiveCredibleBall
