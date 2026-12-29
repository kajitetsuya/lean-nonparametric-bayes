/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LowCap

/-! # Uniform coverage at the low cap
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. Any fixed cap in [0,β] admits an inflation independent of n with coverage tending to one even on the gap examples.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology

variable {I : Type*} {l : Filter I} {n : I → ℝ}
    {k t : Seq} {p B β M u : ℝ}

theorem tendsto_misses (h : mild k p B) (hb : 0 < β) (hM : 0 ≤ M)
    (hp : u ∈ Ioo (0:ℝ) 1) (hn : Tendsto n l atTop) {f : I → Seq → ℝ}
    (hf : ∀ᶠ i in l, Measurable (f i) ∧ ∀ y, f i y ∈ Icc (0:ℝ) β)
    {t : I → Seq} (ht : ∀ᶠ i in l, rectangle β M (t i)) :
    Tendsto (fun i => misses k (t i) (n i) u (lowInflation p B β M) (f i)) l (𝓝 0) := by
  have hx : Tendsto (fun i => effective β p (n i)) l atTop :=
    (tendsto_rpow_atTop (show 0 < 1/(2*β+2*p+1) by have := h.1;positivity)).comp hn
  have hk : Tendsto (fun i => halfBlock (effective β p (n i))) l atTop :=
    tendsto_nat_floor_atTop.comp (hx.atTop_div_const zero_lt_two)
  have hu := tendsto_measure_standard_compl_balanced.comp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hf,ht,hn.eventually (eventually_ge_atTop 1),hx.eventually
    (eventually_ge_atTop 4),hu.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp.1))]
    with i hi hi' hn' he hd
  rw [misses_eq _ _ (zero_lt_one.trans_le hn') hp _ hi.1]
  exact measure_mono fun z hz hw => hz
    (low_inclusion_mem_region h hn' hb hM hi' (hi.2 _) hw he le_rfl hp hd)

theorem lowInflation_coverage_counterexample (h : mild k p B) (hb : 0 < β) (hM : 0 ≤ M)
    (hp : u ∈ Ioo (0:ℝ) 1) (ht : rectangle β M t) {A : ℝ} (hA : A ∈ Icc (0:ℝ) β) :
    ∃ U > 0, ∃ f : ℕ → Seq → ℝ,
      (∀ j : ℕ, 0 < j → rule k j A (f j)) ∧
      Tendsto (fun j : ℕ => misses k t j u U (f j)) atTop (𝓝 0) := by
  have ex (j : ℕ) : ∃ g : Seq → ℝ, Measurable g ∧ (∀ y, g y ∈ Icc (0:ℝ) A) ∧
      (0 < j → ∀ y, regularData k j y → maximizes k j A y (g y)) := by
    by_cases hj : 0 < j
    · obtain ⟨g,hg,hm,ho⟩ := selector_exists h.ne_zero (show (0:ℝ) < j by positivity) hA.1
      exact ⟨g,hg,hm,fun _ => ho⟩
    exact ⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,hA.1⟩,fun h => (hj h).elim⟩
  choose f hf hm ho using ex
  refine ⟨_,lowInflation_pos h.pos hb hM p,f,fun j hj => ⟨hf j,ho j hj⟩,?_⟩
  exact tendsto_misses (t := fun _ => t) (f := f) h hb hM hp tendsto_natCast_atTop_atTop
    (.of_forall fun j => ⟨hf j,fun y => ⟨(hm j y).1,(hm j y).2.trans hA.2⟩⟩)
    (.of_forall fun _ => ht)

end NonparametricBayes.AdaptiveCredibleBall
