/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikeExclusion
public import NonparametricBayes.Coverage.PolishedLimit

/-! # A lower bound on worst-case missed coverage
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The event holds simultaneously for every measurable maximizing choice at each precision.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology
variable {n A u L : ℝ} {K : ℕ}

theorem one_le_missRisk (hn : 1 ≤ n) (ha : 2 ≤ A) (hd : 12 ≤ effective A 0 n)
    (hl : 4 ≤ log (effective A 0 n)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hk : (K:ℝ) ≤ effective A 0 n)
    (hL : 10*(L^2*radiusPrice 1 1 u+8) < unitSpike*degree A 0) :
    1 ≤ missRisk direct 2 32 2 n A u L +
      (2*errorProb 1 n 0 A (tolerance 1)+standard ℕ (balanced K)ᶜ) := by
  have hA : 0 ≤ A := by linarith
  have hi := zero_lt_one.trans_le hn
  obtain ⟨f,hf⟩ := rules_exist direct_mild.ne_zero hi hA
  have ht : polished (adverse n A) 2 32 2 :=
    spike_polished hd (magnitude_pos hn (by linarith))
  have he : misses direct (adverse n A) n u L f ≤ missRisk direct 2 32 2 n A u L :=
    le_iSup_of_le (adverse n A) (le_iSup_of_le ht
      (le_iSup_of_le f (le_iSup_of_le hf le_rfl)))
  rw [misses_eq _ _ hi hu L hf.1] at he
  have hh := measure_standard_le direct_mild hn hA ht.2.1
  rw [← measure_univ (μ := standard ℕ)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add he ((measure_union_le _ _).trans
      (add_le_add hh (le_refl (standard ℕ (balanced K)ᶜ))))))
  intro z _
  by_cases hz : z ∈ goodScore direct (adverse n A) n 0 1 A
  · by_cases hw : z ∈ balanced K
    · exact Or.inl (adverse_notMem_region hn ha hd hl hz (hf.2 _ hz.1) hu hw hk hL)
    exact Or.inr (Or.inr hw)
  exact Or.inr (Or.inl hz)

theorem not_tendsto_missRisk {n A U : Seq} (hu : u ∈ Ioo (0:ℝ) 1)
    (hn : Tendsto n atTop atTop) (ha : Tendsto A atTop atTop)
    {C : ℝ} (hc : 0 < C) (hw : allowed atTop n A C)
    {D : ℝ} (hd : ∀ᶠ j in atTop, U j ∈ Icc (0:ℝ) D) :
    ¬Tendsto (fun j => missRisk direct 2 32 2 (n j) (A j) u (U j)) atTop (𝓝 0) := by
  intro h
  have hx := tendsto_effective (le_refl (0:ℝ)) hc hn hw
  have hb := tendsto_measure_standard_compl_balanced.comp (tendsto_nat_floor_atTop.comp hx)
  have he := ENNReal.Tendsto.const_mul (tendsto_errorProb 1 (le_refl (0:ℝ)) hc hn hw
    (tolerance_pos le_rfl)) (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  have ht := h.add (he.add hb)
  rw [mul_zero,zero_add,zero_add] at ht
  have hv : Tendsto (fun j => unitSpike*degree (A j) 0) atTop atTop := by
    refine (tendsto_atTop_mono' atTop ?_ ha).const_mul_atTop unitSpike_pos
    filter_upwards [ha.eventually (eventually_ge_atTop 0)] with j hj
    unfold degree;linarith
  have hs : (1:ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1),ha.eventually (eventually_ge_atTop 2),
      hx.eventually (eventually_ge_atTop 12),(tendsto_log_atTop.comp hx).eventually
        (eventually_ge_atTop 4),hd,hv.eventually
        (eventually_gt_atTop (10*(D^2*radiusPrice 1 1 u+8)))] with j h₁ h₂ h₃ h₄ h₅ h₆
    refine one_le_missRisk h₁ h₂ h₃ h₄ hu (Nat.floor_le (by linarith)) (lt_of_le_of_lt ?_ h₆)
    have hh := radiusPrice_pos one_pos one_pos hu
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₅.1 h₅.2 2) hh.le]
  exact one_pos.not_ge hs

end NonparametricBayes.AdaptiveCredibleBall
