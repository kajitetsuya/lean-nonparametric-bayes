/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpikeRisk
public import NonparametricBayes.Coverage.CapOscillation

/-! # The two claimed inflation properties may conflict
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. For arbitrary schedules below the ceiling, genuine slow variation, and an upper bound at the actual cap are not simultaneously guaranteed. The two separate positive results remain valid.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology

theorem irregularInflation_coverage_counterexample {u C R D : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hc : 0 < C)
    {U : Seq} (hU : ∀ᶠ n in atTop, 0 < U n)
    (hslow : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => U ⌊t*n⌋₊/U n) atTop (𝓝 1))
    (horder : ∀ᶠ n in atTop, U n ≤ D*R^(oscillating C n)) :
    ¬Tendsto (fun n : ℕ => missRisk direct 2 32 2 n (oscillating C n) u (U n))
      atTop (𝓝 0) := by
  intro h
  have hx : Tendsto (fun j => (highRow j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_highRow
  have he : allowed atTop (fun j => (highRow j:ℝ)) (fun j => oscillating C (highRow j)) C :=
    tendsto_highRow.eventually (oscillating_allowed hc)
  have hd : ∀ᶠ j in atTop, U (highRow j) ∈ Icc (0:ℝ) (2*D) :=
    ((tendsto_highRow.eventually hU).mono fun _ hj => hj.le).and
      (eventually_high_inflation_le hU hslow horder)
  exact not_tendsto_missRisk (U := fun j => U (highRow j)) hu hx (tendsto_oscillating hc) hc he hd
    (h.comp tendsto_highRow)

end NonparametricBayes.AdaptiveCredibleBall
