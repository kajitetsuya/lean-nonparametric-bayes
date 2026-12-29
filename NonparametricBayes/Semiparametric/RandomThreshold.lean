/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuantileMap
public import NonparametricBayes.Semiparametric.LocalizedWeak

/-! # Coverage with random cutoffs under varying sampling laws
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 20 and 43. The event can involve data-dependent boundaries of the same pivot. Strict and weak inequalities are kept distinct.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Z T : ∀ i, Ω i → ℝ} {Q : ProbabilityMeasure ℝ} {p : ℝ}

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem tendsto_real {E : ∀ i, Set (Ω i)} (h : Tendsto (fun i => P i (E i)) l (𝓝 0)) :
    Tendsto (fun i => (P i).real (E i)) l (𝓝 0) := by
  simpa only [measureReal_def,ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem tendsto_measureReal_setOf_le_inverseCDF (hm : ∀ i, Measurable (Z i))
    (h : Tendsto (fun i => law (P i) (hm i)) l (𝓝 Q))
    (ha : (Q : Measure ℝ) ≪ volume) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => (P i).real {x | Z i x ≤ inverseCDF Q p}) l (𝓝 p) := by
  have ht := tendsto_cdf h ha (inverseCDF Q p)
  rw [cdf_inverseCDF_eq ha hp] at ht
  refine ht.congr fun i => ?_
  rw [cdf_eq_real,measureReal_def]
  change ((P i).map (Z i) (Iic _)).toReal = _
  rw [Measure.map_apply (hm i) measurableSet_Iic]
  rfl

theorem tendsto_random_threshold (hm : ∀ i, Measurable (Z i))
    (h : Tendsto (fun i => law (P i) (hm i)) l (𝓝 Q))
    (ha : (Q : Measure ℝ) ≪ volume) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : Tendsto (fun d : Σ i, Ω i => T d.1 d.2) (outerLimit l P) (𝓝 (inverseCDF Q p))) :
    Tendsto (fun i => (P i).real {x | Z i x ≤ T i x}) l (𝓝 p) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a h₀
    obtain ⟨q,hq,hqp⟩ := exists_between (max_lt hp.1 h₀)
    have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨(max_lt_iff.mp hq).1,hqp.trans hp.2⟩
    let t := inverseCDF Q q
    have he : Tendsto (fun i => (P i).real {x | ¬t < T i x}) l (𝓝 0) :=
      tendsto_real (tendsto_outerLimit_iff.mp ht (Ioi t)
        (lt_mem_nhds (inverseCDF_lt_inverseCDF ha hq' hp hqp)))
    have hh := (tendsto_measureReal_setOf_le_inverseCDF hm h ha hq').sub he
    rw [sub_zero] at hh
    filter_upwards [hh.eventually (lt_mem_nhds (max_lt_iff.mp hq).2)] with i hi
    refine hi.trans_le (sub_le_iff_le_add.mpr ?_)
    apply le_trans _ (measureReal_union_le _ _)
    refine measureReal_mono ?_
    intro x hx
    exact or_iff_not_imp_right.mpr fun hn => le_trans hx (not_not.mp hn).le
  intro b h₀
  obtain ⟨q,hpq,hq⟩ := exists_between (lt_min hp.2 h₀)
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans hpq,(lt_min_iff.mp hq).1⟩
  let t := inverseCDF Q q
  have he : Tendsto (fun i => (P i).real {x | ¬T i x < t}) l (𝓝 0) :=
    tendsto_real (tendsto_outerLimit_iff.mp ht (Iio t)
      (gt_mem_nhds (inverseCDF_lt_inverseCDF ha hp hq' hpq)))
  have hh := (tendsto_measureReal_setOf_le_inverseCDF hm h ha hq').add he
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (lt_min_iff.mp hq).2)] with i hi
  refine lt_of_le_of_lt ?_ hi
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  exact or_iff_not_imp_right.mpr fun hn => le_trans hx (not_not.mp hn).le

end NonparametricBayes.FractionalPosterior
