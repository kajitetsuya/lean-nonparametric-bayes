/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapSpacing
public import NonparametricBayes.Coverage.MissedRate

/-! # Vanishing coverage along the prescribed gap subsequence
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The sample sizes, search caps, and inflations are sequences. The same truth is used for all inflations and all measurable optimizing rules.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology
variable {k t ρ L n A : Seq} {p B β M u : ℝ} {f : ℕ → Seq → ℝ}

/-- Eventually, the search caps `A` are at least the raised smoothness level `liftBy` at the
effective dimension. -/
def reaches (A n ρ : Seq) (β p : ℝ) :=
  ∀ᶠ j in atTop, liftBy β (ρ j) (effective β p (n j)) ≤ A j

/-- The inflations `L` grow at most like a constant multiple of `√M * ρ ^ allowance β p`. -/
def permitted (L ρ : Seq) (β p M : ℝ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, |L j| ≤ D*√M*(ρ j)^(allowance β p)

theorem tendsto_measure_experiment_signalTruth_coverage (h : mild k p B) (hb : 0 < β)
    (hn : spacing n ρ β p) (hr : Tendsto ρ atTop atTop)
    (hm : 0 < M) (hc : M*chargePrice B ≤ tolerance B/4)
    (hA : reaches A n ρ β p) (hu : u ∈ Ioo (0:ℝ) 1)
    (hL : permitted L ρ β p M)
    (hf : ∀ᶠ j in atTop, rule k (n j) (A j) (f j)) :
    let t := signalTruth ρ (fun j => effective β p (n j)) β M
    Tendsto (fun j => experiment k (noise (n j)) t (coverage k t (n j) u (L j) (f j)))
      atTop (𝓝 0) := by
  intro t
  let T := fun j => effective β p (n j)
  let D := fun j => effective (β+1/8) p (n j)
  let b := fun j => liftBy β (ρ j) (T j)
  have hs := hn.separated_effective hb h.1
  have hx := hn.tendsto_atTop hb h.1
  have hd : Tendsto D atTop atTop :=
    (tendsto_rpow_atTop (by have := h.1;positivity :
      0 < 1/(2*(β+1/8)+2*p+1))).comp hx
  have ht := hs.tendsto_atTop
  have ha : allowed atTop n b 1 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 1),hs.eventually_square_le,
      (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hx)).eventually
        (eventually_ge_atTop (β+1/8))] with j hj hj' hh
    obtain ⟨h₁,h₂⟩ := lift_bounds (hn.2.1 j) hj hj' β
    exact ⟨hb.le.trans h₁,by rw [one_mul];exact h₂.trans hh⟩
  have he := ENNReal.Tendsto.const_mul (tendsto_errorProb B h.1 one_pos hx ha (tolerance_pos h.2.1))
    (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  have hh := he.add (tendsto_measure_standard_compl_balanced.comp (tendsto_nat_floor_atTop.comp hd))
  rw [mul_zero,zero_add] at hh
  obtain ⟨C,hC,h₀⟩ := hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hf,hA,hs.eventually_square_le,ht.eventually (eventually_gt_atTop 1),
    hd.eventually (eventually_ge_atTop 4),(tendsto_log_atTop.comp hd).eventually
      (eventually_ge_atTop 1),eventually_two_lt_corePrice h.1 hb h.pos hm hu hr hC h₀]
    with j hf' hA' hj hT hD hl hL'
  exact measure_experiment_coverage_le h (hn.1 j) hb (truth_rectangle ρ T β hm) hm hc
      (truth_gap ρ T β M j)
    (hn.2.1 j) hj hD hl hA' (truth_core hs hm β hT) hu
    (Nat.floor_le (by linarith : 0 ≤ D j)) hL' hf'

end NonparametricBayes.AdaptiveCredibleBall
