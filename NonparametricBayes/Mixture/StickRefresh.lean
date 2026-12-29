/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickMixture

/-! # New draws of one coordinate
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. A new independent draw of one coordinate does not change a product measure. So a constraint on one coordinate, given the others, costs a factor. The factor is the largest conditional probability of the constraint divided by the probability of the allowed values. This argument needs no conditional distributions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.StickRefresh
open StickMixture

section Abstract
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π : Measure Ω} {ν : Measure X} [SFinite ν] {T : Ω × X → Ω}

/-- A constraint on a refreshed coordinate. The event `F` implies that the new value is in a set of probability at most `β`, and that every value in `B` gives the event `A`. -/
theorem fiber_le (hT : Measurable T) (h : (π.prod ν).map T = π) {F A : Set Ω} (hF : MeasurableSet F) (hA : MeasurableSet A) {B : Set X} {β b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) (hB : b ≤ ν B)
    (h₁ : ∀ ω x, T (ω,x) ∈ F → ν {y | T (ω,y) ∈ F} ≤ β ∧ ∀ y ∈ B, T (ω,y) ∈ A) : π F ≤ β/b*π A := by
  have hp {S : Set Ω} (hS : MeasurableSet S) : π S = ∫⁻ ω, ν {y | T (ω,y) ∈ S} ∂π := by
    conv_lhs => rw [← h]
    rw [Measure.map_apply hT hS,Measure.prod_apply (hT hS)]
    rfl
  have hs : Measurable fun ω => ν {y | T (ω,y) ∈ A} := measurable_measure_prodMk_left (hT hA)
  rw [hp hF,hp hA,← lintegral_const_mul _ hs]
  refine lintegral_mono fun ω => ?_
  rcases eq_empty_or_nonempty {y | T (ω,y) ∈ F} with h₂ | ⟨x,hx⟩
  · rw [h₂,measure_empty]
    exact zero_le
  · obtain ⟨h₃,h₄⟩ := h₁ ω x hx
    calc _ ≤ β := h₃
      _ = β/b*b := (ENNReal.div_mul_cancel hb₀ hb).symm
      _ ≤ _ := mul_le_mul_right (hB.trans (measure_mono (show B ⊆ {y | T (ω,y) ∈ A} from h₄))) _
end Abstract

section Coordinate
variable {I X : Type*} [DecidableEq I] [MeasurableSpace X]

theorem measurable_set (i : I) : Measurable fun p : (I → X) × X => Function.update p.1 i p.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst h
    simpa using measurable_snd
  · have h₁ : Measurable fun p : (I → X) × X => p.1 j := (measurable_pi_apply j).comp measurable_fst
    simpa [Function.update_of_ne h] using h₁

/-- A new draw of one coordinate does not change a product measure. -/
theorem map_update_fst_eq_infinitePi (η : I → Measure X) [∀ i, IsProbabilityMeasure (η i)] (i : I) :
    ((Measure.infinitePi η).prod (η i)).map (fun p => Function.update p.1 i p.2) =
      Measure.infinitePi η := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have h₁ : (fun p : (I → X) × X => Function.update p.1 i p.2) ⁻¹' (Set.pi s t) = Set.pi (s.erase i) t ×ˢ (if i ∈ s then t i else univ) := by
    ext p
    simp only [mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_erase]
    constructor
    · refine fun h => ⟨fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2,?_⟩
      split_ifs with h₀
      · simpa using h i h₀
      · trivial
    · intro h j hj
      by_cases h₀ : j = i
      · subst h₀
        have h₂ := h.2
        rw [ite_eq_left hj] at h₂
        simpa using h₂
      · simpa [Function.update_of_ne h₀] using h.1 j ⟨h₀,hj⟩
  rw [Measure.map_apply (measurable_set i) (MeasurableSet.pi (Finset.countable_toSet s) fun j hj => ht j (Finset.mem_coe.mp hj)),h₁,Measure.prod_prod,Measure.infinitePi_pi _ fun j hj => ht j (Finset.mem_of_mem_erase hj)]
  by_cases h : i ∈ s
  · rw [ite_eq_left h,Finset.prod_erase_mul _ _ h]
  · rw [ite_eq_right h,measure_univ,mul_one,Finset.erase_eq_of_notMem h]
end Coordinate

section Location
variable {E : Type*} [MeasurableSpace E]

/-- The parameter with a new location of one atom. -/
def move (i : ℕ) (p : (ℕ → ℝ × E) × E) : ℕ → ℝ × E := Function.update p.1 i ((p.1 i).1,p.2)

theorem measurable_move (i : ℕ) : Measurable (move (E := E) i) := by
  have h : Measurable fun p : (ℕ → ℝ × E) × E => (p.1,((p.1 i).1,p.2)) := measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_fst).fst.prodMk measurable_snd)
  exact (measurable_set i).comp h

omit [MeasurableSpace E] in
theorem move_fst (i j : ℕ) (p : (ℕ → ℝ × E) × E) : (move i p j).1 = (p.1 j).1 := by
  by_cases h : j = i
  · subst h; simp [move]
  · simp [move,Function.update_of_ne h]

omit [MeasurableSpace E] in
theorem move_self (i : ℕ) (p : (ℕ → ℝ × E) × E) : (move i p i).2 = p.2 := by simp [move]

omit [MeasurableSpace E] in
theorem snd_move_eq_snd_fst {i j : ℕ} (h : j ≠ i) (p : (ℕ → ℝ × E) × E) : (move i p j).2 =
    (p.1 j).2 := by simp [move,Function.update_of_ne h]

omit [MeasurableSpace E] in
theorem weight_move_eq (i j : ℕ) (p : (ℕ → ℝ × E) × E) : weight (move i p) j =
    weight p.1 j := by simp only [weight,move_fst]

/-- A new location of one atom does not change the law of the parameters. -/
theorem map_move_eq_sticks {m : ℝ≥0} (hm : 0 < m) (G : Measure E) [IsProbabilityMeasure G] (i : ℕ) :
    ((sticks m G).prod G).map (move i) = sticks m G := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have := isProbabilityMeasure_sticks G hm
  have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
  have hr : ∀ F : (ℕ → ℝ × E) → ℝ≥0∞, Measurable F → ∫⁻ z, F z ∂sticks m G = ∫⁻ z, ∫⁻ p, F (Function.update z i p) ∂(betaMeasure 1 (m : ℝ)).prod G ∂sticks m G := fun F hF => by
    conv_lhs => rw [sticks,← map_update_fst_eq_infinitePi (fun _ : ℕ => (betaMeasure 1 (m : ℝ)).prod G) i]
    have h₁ : Measurable fun p : (ℕ → ℝ × E) × ℝ × E => F (Function.update p.1 i p.2) := hF.comp (measurable_set i)
    rw [lintegral_map hF (measurable_set i),lintegral_prod _ h₁.aemeasurable]
    rfl
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm' : Measurable fun p : (ℕ → ℝ × E) × E => F (move i p) := hF.comp (measurable_move i)
  have hi : Measurable fun z => ∫⁻ x, F (move i (z,x)) ∂G := hm'.lintegral_prod_right'
  rw [lintegral_map hF (measurable_move i),lintegral_prod _ hm'.aemeasurable,hr _ hi,hr F hF]
  refine lintegral_congr fun z => ?_
  have h₁ : Measurable fun p : ℝ × E => F (Function.update z i p) := hF.comp ((measurable_set i).comp (measurable_const.prodMk measurable_id))
  rw [lintegral_prod _ h₁.aemeasurable]
  have h₂ (p : ℝ × E) (x : E) : move i (Function.update z i p,x) = Function.update z i (p.1,x) := by simp [move]
  simp only [h₂]
  have h₃ : Measurable fun v : ℝ => ∫⁻ x, F (Function.update z i (v,x)) ∂G := h₁.lintegral_prod_right'
  have h₄ : Measurable fun p : ℝ × E => ∫⁻ x, F (Function.update z i (p.1,x)) ∂G := h₃.comp measurable_fst
  rw [lintegral_prod _ h₄.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
end Location

end NonparametricBayes.StickRefresh
end
