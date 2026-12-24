/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Measurable maps from standard Borel spaces are perfect
van der Vaart and Wellner (2023), Section 1.2: a map is perfect if the outer measure of every set under the image measure is the outer measure of its preimage. Every measurable map from a standard Borel space with a finite measure to a second countable Hausdorff space with its Borel sets is perfect. The sets do not have to be measurable.
-/
@[expose] public section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace NonparametricBayes.PerfectMaps

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {T : X → Y}

/-- A continuous map on a Polish space is perfect. -/
theorem continuous_outer [TopologicalSpace X] [PolishSpace X] [BorelSpace X] (hT : Continuous T) (hm : Measurable T) (A : Set Y) : μ.map T A = μ (T ⁻¹' A) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (Measure.le_map_apply hm.aemeasurable A)
  let B := toMeasurable μ (T ⁻¹' A)
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
  obtain ⟨K,hK,hc,hμ⟩ := hB.compl.exists_isCompact_lt_add (measure_ne_top μ _) hε'
  have hT' : IsClosed (T '' K) := (hc.image hT).isClosed
  have hA : A ⊆ (T '' K)ᶜ := by
    rintro y hy ⟨x,hx,rfl⟩
    exact hK hx (subset_toMeasurable μ _ hy)
  calc μ.map T A ≤ μ.map T (T '' K)ᶜ := measure_mono hA
    _ = μ (T ⁻¹' (T '' K)ᶜ) := Measure.map_apply hm hT'.measurableSet.compl
    _ ≤ μ Kᶜ := measure_mono (compl_subset_compl.mpr (subset_preimage_image T K))
    _ ≤ μ B+ε := by
      have h₄ : μ K+μ Kᶜ = μ B+μ Bᶜ := (measure_add_measure_compl hc.isClosed.measurableSet).trans (measure_add_measure_compl hB).symm
      have h₅ : μ K+μ Kᶜ ≤ μ K+(μ B+ε) := by
        rw [h₄]
        refine (add_le_add le_rfl hμ.le).trans_eq ?_
        ring
      exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h₅
    _ = μ (T ⁻¹' A)+ε := by rw [measure_toMeasurable]

/-- The outer measure of a set under an image measure is the outer measure of its preimage. -/
theorem map_outer [StandardBorelSpace X] [SecondCountableTopology Y] (hT : Measurable T) (A : Set Y) : μ.map T A = μ (T ⁻¹' A) := by
  let := upgradeStandardBorel X
  obtain ⟨t,h₁,h₂,h₃⟩ := hT.exists_continuous
  have hb : @BorelSpace X t _ := @BorelSpace.mk X t _ ((eq_borel_upgradeStandardBorel X).trans (@borel_eq_borel_of_le X t _ h₃ (UpgradedStandardBorel.toPolishSpace) h₁).symm)
  exact @continuous_outer X Y _ _ _ _ _ μ _ T t h₃ hb h₂ hT A

end NonparametricBayes.PerfectMaps
