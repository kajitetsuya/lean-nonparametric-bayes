/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchSchedule

/-! # Simultaneous exclusion and diameter diagnostics for every maximizing rule
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, both conclusions, PDF p. 14. Both distances use the same experiment. Every outcome in the support of the truth yields both diagnostics, each for the corresponding distance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology
attribute [local instance] openUniform_probability

variable {m y : ℕ} {p L : ℝ}

def zone (m : ℕ) := reveal (tokens m) (leak m)

theorem selected_concentration (hm : 1 < m) (hn : 1 ≤ (m:ℝ)) (hy : y ∈ tokens m)
    [IsMarkovKernel (searchRow (tokens m) hn (leak m) y)]
    {Q : Kernel ℕ ℝ} [IsMarkovKernel Q]
    (hq : IsPosterior openUniform (searchRow (tokens m) hn (leak m) y) Q) :
    1-(m:ℝ)⁻¹ ≤ (tagged y (Q y)).real (zone m) := by
  have hp : 0 < m := by omega
  have ht := tagged_tail hn (tokens_positive hp) hy (leak_valid hp) hq
  rw [leak_ratio hp] at ht
  have hh : (tagged y (Q y)).real (zone m)ᶜ ≤ (m:ℝ)⁻¹ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hz : MeasurableSet (zone m) := reveal_measurable _ _
  rw [measureReal_compl hz,probReal_univ] at hh
  linarith

theorem search_failure (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ (hn : 1 ≤ (m:ℝ)) (y k : ℕ), y ∈ tokens m →
      best (fun _ => openUniform) (score (tokens m) hn (leak m)) (candidates m) y k →
      ∀ [IsMarkovKernel (searchRow (tokens m) hn (leak m) k)]
        (Q : Kernel ℕ ℝ) [IsMarkovKernel Q],
        IsPosterior openUniform (searchRow (tokens m) hn (leak m) k) Q →
        k = y ∧
        origin ∉ region (tagged k (Q y)) (separation (zone m) m 0) (center m) p (L*√(log m)) ∧
        origin ∈ region (tagged k (Q y)) (separation (zone m) m (1/2)) (center m) p 1 ∧
        ((0,1/4) : Point) ∈ region (tagged k (Q y)) (separation (zone m) m (1/2)) (center m) p 1 ∧
        separation (zone m) m (1/2) origin (0,1/4) = 1/4 := by
  have hn' : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hn'
  filter_upwards [eventually_gt_atTop 1,hn'.eventually (eventually_ge_atTop 4),
    hn'.eventually (inflation_too_small L),hi.eventually (gt_mem_nhds hp.1),
    hi.eventually (gt_mem_nhds (sub_pos.mpr hp.2))] with m hm h₄ hs h₁ h₂
  change (m:ℝ)⁻¹ < p at h₁
  change (m:ℝ)⁻¹ < 1-p at h₂
  intro hn y k hy hk inst Q hQ hq
  have ht : 0 < m := by omega
  have h₀ := tokens_positive ht
  have ha := leak_valid ht
  have he := (token_best hn h₀ hy ha.2 (tokens_subset m hy) (leak_beats hm) k).mp hk
  subst k
  have hc := selected_concentration hm hn hy hq
  have hz : MeasurableSet (zone m) := reveal_measurable _ _
  have hf : ∀ x, ((0,x) : Point) ∉ zone m := reveal_first h₀ _
  refine ⟨rfl,?_,shifted_pair hz hf h₄ hp hz (by linarith)
    (fun _ h => ⟨h,reveal_interval ha.2 h⟩)⟩
  refine exceptional_miss (E := zone m) (b := 1/(m:ℝ)^2)
    (separation_measurable hz _ _ _) hp (by linarith) ?_ (by positivity) ?_
  · intro z h
    simpa using (band_distance (zero_lt_one.trans_le hn) (le_refl (0:ℝ)) hf h
      (reveal_interval ha.2 h)).2
  rw [anchor_distance hf]
  exact hs

end NonparametricBayes.SieveCoverage
