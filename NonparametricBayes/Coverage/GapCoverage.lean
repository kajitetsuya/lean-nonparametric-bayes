/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapLimit

/-! # The cap condition and the fixed-truth comparison
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. A cap at least β+1/8 eventually suffices for the negative example. A cap at most β instead admits a fixed multiplier yielding coverage tending to one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open scoped Topology
variable {k ρ L n A : Seq} {p B β M u : ℝ}

theorem reaches_of_large (hn : spacing n ρ β p) (hb : 0 < β) (hp : 0 ≤ p)
    (hA : ∀ᶠ j in atTop, β+1/8 ≤ A j) : reaches A n ρ β p := by
  have h := hn.separated_effective hb hp
  filter_upwards [hA,h.eventually_square_le,h.tendsto_atTop.eventually (eventually_gt_atTop 1)]
    with j hj hs ht using (lift_bounds (hn.2.1 j) ht hs β).2.trans hj

theorem permitted_const (hr : Tendsto ρ atTop atTop) (hb : 0 < β) (hp : 0 ≤ p)
    (hm : 0 < M) (U : ℝ) : permitted (fun _ => U) ρ β p M := by
  have he := (allowance_pos_and_two_mul_allowance_lt_span hb hp).1
  have ht := ((tendsto_rpow_atTop he).comp hr).const_mul_atTop (sqrt_pos.mpr hm)
  exact ⟨1,one_pos,by simpa only [one_mul] using! ht.eventually (eventually_ge_atTop |U|)⟩

theorem gapSignal_coverage_counterexample (h : mild k p B) (hb : 0 < β)
    (hn : spacing n ρ β p) (hr : Tendsto ρ atTop atTop)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧
    let t := signalTruth ρ (fun j => effective β p (n j)) β M
    t 0 = 0 ∧ rectangle β M t ∧ Summable (fun i => t i^2) ∧
    (∀ A, reaches A n ρ β p → ∀ L, permitted L ρ β p M →
      ∀ f : ℕ → Seq → ℝ, (∀ᶠ j in atTop, rule k (n j) (A j) (f j)) →
      Tendsto (fun j => experiment k (noise (n j)) t (coverage k t (n j) u (L j) (f j)))
        atTop (𝓝 0)) ∧
    (∀ b ∈ Icc (0:ℝ) β, ∃ U > 0, permitted (fun _ => U) ρ β p M ∧
      ∃ f : ℕ → Seq → ℝ, (∀ j, rule k (n j) b (f j)) ∧
      Tendsto (fun j => experiment k (noise (n j)) t (coverage k t (n j) u U (f j)))
        atTop (𝓝 1)) := by
  obtain ⟨M,hm,hc⟩ := exists_chargePrice_le_tolerance_div h.2.1
  refine ⟨M,hm,?_⟩
  intro t
  have ht : rectangle β M t := truth_rectangle _ _ β hm
  refine ⟨by simp [t,signalTruth],ht,rect_summable ht hb,
    fun _ hA _ hL _ hf => tendsto_measure_experiment_signalTruth_coverage h hb hn hr hm hc hA hu hL
      hf,?_⟩
  intro b hb'
  have ex (j : ℕ) := selector_exists h.ne_zero (zero_lt_one.trans_le (hn.1 j)) hb'.1
  choose f hf hF h₀ using ex
  let U := lowInflation p B β M
  refine ⟨U,lowInflation_pos h.pos hb hm.le p,permitted_const hr hb h.1 hm U,
    f,fun j => ⟨hf j,h₀ j⟩,?_⟩
  have hl := tendsto_misses (t := fun _ => t) (f := f) h hb hm.le hu (hn.tendsto_atTop hb h.1)
    (.of_forall fun j => ⟨hf j,fun y => ⟨(hF j y).1,(hF j y).2.trans hb'.2⟩⟩)
    (.of_forall fun _ => ht)
  have he := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hl
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at he
  refine he.congr fun j => ?_
  exact (prob_compl_eq_one_sub (coverage_measurable k t (n j) U hu (hf j)).compl).symm.trans
    (by rw [compl_compl])

end NonparametricBayes.AdaptiveCredibleBall
