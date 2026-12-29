/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ExceptionalMass
public import NonparametricBayes.Posterior.Update

/-! # Evidence accounting for a dominating exceptional region
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. Compare unnormalized mass directly to ordinary mass and leave room for every fixed interior credible level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ρ F : Measure X}
    {E : Set X} {w : X → ℝ≥0∞}

theorem exceptional_normalizer_mem_Ioo (hE : MeasurableSet E)
    (he : (∫⁻ x in E, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (ho : (∫⁻ x in Eᶜ, w x ∂ρ) < ∞) :
    (∫⁻ x, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  rw [← lintegral_add_compl _ hE]
  exact ⟨he.1.trans_le le_self_add,ENNReal.add_lt_top.mpr ⟨he.2,ho⟩⟩

theorem measure_weightedUpdate_compl_le (hE : MeasurableSet E)
    (he : (∫⁻ x in E, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (ho : (∫⁻ x in Eᶜ, w x ∂ρ) < ∞) :
    weightedUpdate ρ w F Eᶜ ≤ (∫⁻ x in Eᶜ, w x ∂ρ)/(∫⁻ x in E, w x ∂ρ) := by
  rw [weightedUpdate_apply (exceptional_normalizer_mem_Ioo hE he ho) hE.compl]
  exact ENNReal.div_le_div_left (setLIntegral_le_lintegral E w) _

theorem tendsto_measureReal_weightedUpdate {I : Type*} {l : Filter I} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {ρ F : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (F i)] {E : ∀ i, Set (X i)}
    {w : ∀ i, X i → ℝ≥0∞} {r : I → ℝ≥0∞}
    (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, MeasurableSet (E i) ∧
      (∫⁻ x in E i, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞ ∧
      (∫⁻ x in (E i)ᶜ, w i x ∂ρ i) < ∞ ∧
      (∫⁻ x in (E i)ᶜ, w i x ∂ρ i)/(∫⁻ x in E i, w i x ∂ρ i) ≤ r i) :
    Tendsto (fun i => (weightedUpdate (ρ i) (w i) (F i)).real (E i)) l (𝓝 1) := by
  have he : Tendsto (fun i => weightedUpdate (ρ i) (w i) (F i) (E i)ᶜ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [h] with i hi using (measure_weightedUpdate_compl_le hi.1 hi.2.1 hi.2.2.1).trans
      hi.2.2.2
  have hx := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he).const_sub 1
  rw [ENNReal.toReal_zero,sub_zero] at hx
  refine hx.congr' ?_
  filter_upwards [h] with i hi
  change 1-(weightedUpdate (ρ i) (w i) (F i)).real (E i)ᶜ = _
  rw [measureReal_compl hi.1,probReal_univ,sub_sub_cancel]

end NonparametricBayes.SieveCoverage
