/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Eventwise additive random charges with a countably additive mean
GV (2017), Theorem 3.1, pp. 27–28. Each assertion may fail on its own
null set. There is no assumption of a common event of pathwise additivity.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- An event-indexed process. The extension results below assume a finite mean measure.
Nonnegativity and finite additivity are only required event by event. -/
structure IsRandomCharge (π : Measure Ω) (Z : Set X → Ω → ℝ) (μ : Measure X) : Prop where
  measurable : ∀ s, MeasurableSet s → Measurable (Z s)
  nonneg : ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, 0 ≤ Z s ω
  full : ∀ᵐ ω ∂π, Z univ ω = 1
  add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
    ∀ᵐ ω ∂π, Z (s ∪ t) ω = Z s ω + Z t ω
  mean : ∀ s, MeasurableSet s → (∫ ω, Z s ω ∂π) = μ.real s

variable {π : Measure Ω} {μ : Measure X} {Z : Set X → Ω → ℝ}

theorem IsRandomCharge.mono (h : IsRandomCharge π Z μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    Z s ≤ᵐ[π] Z t := by
  have ha := h.add s (t \ s) hs (ht.diff hs) disjoint_sdiff_right
  rw [union_sdiff_cancel hst] at ha
  filter_upwards [ha,h.nonneg _ (ht.diff hs)] with ω he hh
  exact (le_add_of_nonneg_right hh).trans_eq he.symm

theorem IsRandomCharge.le_one (h : IsRandomCharge π Z μ)
    {s : Set X} (hs : MeasurableSet s) : ∀ᵐ ω ∂π, Z s ω ≤ 1 := by
  filter_upwards [h.mono hs MeasurableSet.univ (subset_univ s),h.full] with ω he hf
  exact he.trans_eq hf

theorem IsRandomCharge.empty (h : IsRandomCharge π Z μ) : ∀ᵐ ω ∂π, Z ∅ ω = 0 := by
  have ha := h.add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (by simp)
  simp only [empty_union] at ha
  filter_upwards [ha] with ω he
  linarith

theorem IsRandomCharge.compl (h : IsRandomCharge π Z μ) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂π, Z sᶜ ω = 1-Z s ω := by
  have ha := h.add s sᶜ hs hs.compl disjoint_compl_right
  rw [union_compl_self] at ha
  filter_upwards [ha,h.full] with ω he hf
  linarith

variable [IsFiniteMeasure π]

theorem IsRandomCharge.integrable (h : IsRandomCharge π Z μ)
    {s : Set X} (hs : MeasurableSet s) : Integrable (Z s) π := by
  refine (integrable_const (1:ℝ)).mono' (h.measurable s hs).aestronglyMeasurable ?_
  filter_upwards [h.nonneg s hs,h.le_one hs] with ω hn hu
  rwa [Real.norm_of_nonneg hn]

variable [IsFiniteMeasure μ]

theorem IsRandomCharge.ae_tendsto_from_below (h : IsRandomCharge π Z μ)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (hm : Monotone s) :
    ∀ᵐ ω ∂π, Tendsto (fun n => Z (s n) ω) atTop (𝓝 (Z (⋃ n, s n) ω)) := by
  have hu := MeasurableSet.iUnion hs
  refine tendsto_of_integral_tendsto_of_monotone (f := fun n => Z (s n))
    (fun n => h.integrable (hs n)) (h.integrable hu) ?_ ?_ ?_
  · simp_rw [fun n => h.mean _ (hs n),h.mean _ hu]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij =>
      h.mono (hs i) (hs j) (hm hij)
  exact ae_all_iff.mpr fun i => h.mono (hs i) hu (subset_iUnion s i)

theorem IsRandomCharge.ae_tendsto_from_above (h : IsRandomCharge π Z μ)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (hm : Antitone s) :
    ∀ᵐ ω ∂π, Tendsto (fun n => Z (s n) ω) atTop (𝓝 (Z (⋂ n, s n) ω)) := by
  have hu := MeasurableSet.iInter hs
  refine tendsto_of_integral_tendsto_of_antitone (f := fun n => Z (s n))
    (fun n => h.integrable (hs n)) (h.integrable hu) ?_ ?_ ?_
  · simp_rw [fun n => h.mean _ (hs n),h.mean _ hu]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun i => (hs i).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩)
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij =>
      h.mono (hs j) (hs i) (hm hij)
  exact ae_all_iff.mpr fun i => h.mono hu (hs i) (iInter_subset s i)

end NonparametricBayes
