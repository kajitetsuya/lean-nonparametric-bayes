/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.PolishedCoverage

/-! # Conservative adaptive coverage over the full polished class
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Convergence of the worst missed-coverage probability to zero gives coverage tending uniformly to one. The result allows unbounded norms and drifting truths.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology

variable {I : Type*} {l : Filter I} {n A U : I → ℝ} {k : Seq}
    {p B ρ L C u : ℝ} {M : ℕ}

theorem eventually_ready (ρ : ℝ) (M : ℕ) {N : I → ℝ} (h : Tendsto N l atTop) :
    ∀ᶠ i in l, ready (N i) ρ M := by
  filter_upwards [h.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp h).eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop ((2*ρ)^2)),
    h.eventually (eventually_ge_atTop ((M:ℝ)*ρ))] with i h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

theorem tendsto_missRisk (h : mild k p B) (hr : 2 ≤ ρ) (hl : 0 ≤ L) (hp : u ∈ Ioo (0:ℝ) 1)
    (hc : 0 < C) (hn : Tendsto n l atTop) (ha : allowed l n A C)
    (hu : ∀ᶠ i in l, sufficient p B ρ L (A i) ≤ U i) (M : ℕ) :
    Tendsto (fun i => missRisk k ρ L M (n i) (A i) u (U i)) l (𝓝 0) := by
  have hx := tendsto_effective h.1 hc hn ha
  have hk : Tendsto (fun i => halfBlock (effective (A i) p (n i))) l atTop :=
    tendsto_nat_floor_atTop.comp (hx.atTop_div_const zero_lt_two)
  have hz := tendsto_measure_standard_compl_balanced.comp hk
  have he := ENNReal.Tendsto.const_mul (tendsto_errorProb B h.1 hc hn ha (tolerance_pos h.2.1))
    (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  have hh := he.add hz
  rw [mul_zero,zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1),ha,eventually_ready ρ M hx,
    hz.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp.1)),hu] with i hi hi' ht hd h₀
  exact missRisk_le h hi hi'.1 hr hl ht le_rfl hp hd h₀

theorem polishedTail_coverage (h : mild k p B) (hr : 2 ≤ ρ) (hl : 0 ≤ L) (hp : u ∈ Ioo (0:ℝ) 1)
    {b : ℝ} (hb : 0 ≤ b) (M : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ T ≥ R,
      Tendsto (fun j : ℕ => missRisk k ρ L M j b u T) atTop (𝓝 0) := by
  refine ⟨sufficient p B ρ L b,sufficient_pos hr hl h.2.1 p b,fun T ht => ?_⟩
  refine tendsto_missRisk (A := fun _ => b) (U := fun _ => T) h hr hl hp one_pos
    tendsto_natCast_atTop_atTop ?_ (.of_forall fun _ => ht) M
  have hh := (tendsto_sqrt_atTop.comp tendsto_log_atTop).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop b)] with i hi
  exact ⟨hb,by rw [one_mul];exact hi⟩

end NonparametricBayes.AdaptiveCredibleBall
