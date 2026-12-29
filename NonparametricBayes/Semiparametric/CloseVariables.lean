/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalizedWeak
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Close variables have the same weak limit
If the distance between two random elements tends to zero in probability, a weak limit of the laws of one is a weak limit of the laws of the other. The filter is arbitrary, so the statement applies to convergence in outer probability. The result is used here in the proof of Theorem 1 of Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), pp. 1032–1033.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.OneStep

variable {I E : Type*} {l : Filter I} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The Lévy–Prokhorov distance is at most `δ` if the variables differ by `δ` or more with probability at most `δ`. -/
theorem prokhorov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {δ : ℝ} (h : P {ω | δ ≤ dist (Y ω) (X ω)} ≤ ENNReal.ofReal δ) : levyProkhorovDist (P.map Y) (P.map X) ≤ δ := by
  have hδ : 0 ≤ δ := by
    by_contra hc
    have hc := not_le.mp hc
    have e : {ω | δ ≤ dist (Y ω) (X ω)} = Set.univ := Set.eq_univ_of_forall fun ω => hc.le.trans dist_nonneg
    rw [e,measure_univ,ENNReal.ofReal_of_nonpos hc.le] at h
    exact one_ne_zero (nonpos_iff_eq_zero.mp h)
  have h₁ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹IsProbabilityMeasure P›
  have h₂ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹IsProbabilityMeasure P›
  refine levyProkhorovDist_le_of_forall_le _ _ hδ fun ε B hε hB => ?_
  rw [Measure.map_apply hY hB,Measure.map_apply hX Metric.isOpen_thickening.measurableSet]
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ {ω | δ ≤ dist (Y ω) (X ω)}).trans
    (add_le_add le_rfl (h.trans (ENNReal.ofReal_le_ofReal hε.le))))
  by_cases hd : δ ≤ dist (Y ω) (X ω)
  · exact Or.inr hd
  · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨Y ω,hω,by rw [dist_comm];exact (not_le.mp hd).trans hε⟩)

/-- Variables whose distance vanishes in probability have the same weak limits. -/
theorem tendsto_weak_of_close [SecondCountableTopology E] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X Y : ∀ i, Ω i → E} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) {μ ν : I → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hμ : ∀ i, (μ i : Measure E) = (P i).map (X i)) (hν : ∀ i, (ν i : Measure E) = (P i).map (Y i))
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) (hx : Tendsto μ l (𝓝 Q)) : Tendsto ν l (𝓝 Q) := by
  have h₁ := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := E)).continuousAt.tendsto.comp hx
  have h₂ : Tendsto (fun i => LevyProkhorov.ofMeasure (ν i)) l (𝓝 (LevyProkhorov.ofMeasure Q)) := by
    refine (tendsto_iff_of_dist ?_).mpr h₁
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le dist_nonneg,fun a ha => ?_⟩
    filter_upwards [(h (a/2) (half_pos ha)).eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos ha))] with i hi
    have h₃ := prokhorov_le (hX i) (hY i) hi
    rw [← hμ,← hν] at h₃
    exact h₃.trans_lt (half_lt_self ha)
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := E)).continuousAt.tendsto.comp h₂

/-- The version for real variables and their laws. -/
theorem tendsto_law_of_close {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {X Y : ∀ i, Ω i → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) {Q : ProbabilityMeasure ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε ≤ |Y i ω-X i ω|}) l (𝓝 0))
    (hx : Tendsto (fun i => FractionalPosterior.law (P i) (hX i)) l (𝓝 Q)) : Tendsto (fun i => FractionalPosterior.law (P i) (hY i)) l (𝓝 Q) :=
  tendsto_weak_of_close hX hY (fun _ => rfl) (fun _ => rfl) h hx

end NonparametricBayes.OneStep
