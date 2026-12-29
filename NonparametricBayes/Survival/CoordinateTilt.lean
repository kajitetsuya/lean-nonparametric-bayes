/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Product
public import Mathlib.Probability.ProductMeasure

/-! # Weights on finitely many coordinates of an infinite product
GV (2017), Theorem 13.5, p. 400. Independent variables stay independent if the product law is weighted by a product of functions of finitely many coordinates. Only the laws of these coordinates change.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoordinateTilt

variable {J Y : Type*} [MeasurableSpace Y] (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]

/-- The mean of a product of functions of different coordinates. -/
theorem lintegral_coordinates (K : Finset J) {g : J → Y → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) : ∫⁻ s, ∏ j ∈ K, g j (s j) ∂Measure.infinitePi B = ∏ j ∈ K, ∫⁻ y, g j y ∂B j := by
  have m₁ : Measurable (K.restrict : (J → Y) → (K → Y)) := Finset.measurable_restrict K
  have m₂ : Measurable fun s : K → Y => ∏ j : K, g j (s j) := Finset.measurable_fun_prod _ fun j _ => (hg j).comp (measurable_pi_apply j)
  have h₁ (s : J → Y) : ∏ j ∈ K, g j (s j) = ∏ j : K, g j (K.restrict s j) := (Finset.prod_coe_sort K fun j => g j (s j)).symm
  simp_rw [h₁]
  rw [← lintegral_map m₂ m₁,Measure.infinitePi_map_restrict,lintegral_pi_prod fun j : K => hg j]
  exact Finset.prod_coe_sort K fun j => ∫⁻ y, g j y ∂B j

variable {B} {B' : J → Measure Y} [∀ j, IsProbabilityMeasure (B' j)] {w : J → Y → ℝ≥0∞} {c : J → ℝ≥0∞} {K : Finset J}

/-- The change of finitely many coordinates of a product law. -/
theorem lintegral_infinitePi_eq (hw : ∀ j, Measurable (w j)) (hc : ∀ j ∈ K, c j ≠ ⊤)
    (h : ∀ j ∈ K, ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ y, w j y*f y ∂B j = c j*∫⁻ y, f y ∂B' j)
      (h' : ∀ j ∉ K, B' j = B j) {H : (J → Y) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ s, (∏ j ∈ K, w j (s j))*H s ∂Measure.infinitePi B = (∏ j ∈ K, c j)*∫⁻ s, H s ∂Measure.infinitePi B' := by
  classical
  have hW : Measurable fun s : J → Y => ∏ j ∈ K, w j (s j) := Finset.measurable_fun_prod _ fun j _ => (hw j).comp (measurable_pi_apply j)
  have h₁ : ∫⁻ s, ∏ j ∈ K, w j (s j) ∂Measure.infinitePi B = ∏ j ∈ K, c j := by
    rw [lintegral_coordinates B K hw]
    refine Finset.prod_congr rfl fun j hj => ?_
    have h₂ := h j hj (fun _ => 1) measurable_const
    simpa only [mul_one,lintegral_one,measure_univ] using h₂
  by_cases h₀ : ∏ j ∈ K, c j = 0
  · rw [h₀] at h₁ ⊢
    rw [zero_mul]
    refine (lintegral_congr_ae (((lintegral_eq_zero_iff hW).mp h₁).mono fun s hs => ?_)).trans lintegral_zero
    have h₂ : ∏ j ∈ K, w j (s j) = 0 := hs
    rw [h₂,zero_mul]
  · have ht : ∏ j ∈ K, c j ≠ ⊤ := ENNReal.prod_ne_top hc
    have h₂ : (∏ j ∈ K, c j)⁻¹ • (Measure.infinitePi B).withDensity (fun s => ∏ j ∈ K, w j (s j)) = Measure.infinitePi B' := by
      refine Measure.eq_infinitePi _ fun S t hS => ?_
      let g (j : J) (y : Y) : ℝ≥0∞ := (if j ∈ K then w j y else 1)*(if j ∈ S then (t j).indicator 1 y else 1)
      have hg (j : J) : Measurable (g j) := by
        refine Measurable.mul ?_ ?_
        · split_ifs
          · exact hw j
          · exact measurable_const
        · split_ifs with hj
          · exact measurable_one.indicator (hS j hj)
          · exact measurable_const
      have m : MeasurableSet (Set.pi (S : Set J) t) := MeasurableSet.pi S.countable_toSet fun j hj => hS j (Finset.mem_coe.mp hj)
      have h₃ (s : J → Y) : (Set.pi (S : Set J) t).indicator (fun s => ∏ j ∈ K, w j (s j)) s = ∏ j ∈ K ∪ S, g j (s j) := by
        have h₄ : ∏ j ∈ K ∪ S, g j (s j) = (∏ j ∈ K, w j (s j))*∏ j ∈ S, (t j).indicator (1 : Y → ℝ≥0∞) (s j) := by
          rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.prod_ite_mem,Finset.union_inter_cancel_left,Finset.union_inter_cancel_right]
        rw [h₄]
        by_cases hs : s ∈ Set.pi (S : Set J) t
        · rw [indicator_of_mem hs,Finset.prod_eq_one fun j hj => indicator_of_mem (hs j hj) _,mul_one]
        · rw [indicator_of_notMem hs]
          have h₅ : ∃ j ∈ S, s j ∉ t j := by
            by_contra! h₆
            exact hs fun j hj => h₆ j hj
          obtain ⟨j,hj,h₆⟩ := h₅
          rw [Finset.prod_eq_zero hj (indicator_of_notMem h₆ _),mul_zero]
      have h₄ (j : J) : ∫⁻ y, g j y ∂B j = (if j ∈ K then c j else 1)*(if j ∈ S then B' j (t j) else 1) := by
        have h₅ : ∫⁻ y, (if j ∈ S then (t j).indicator (1 : Y → ℝ≥0∞) y else 1) ∂B' j = if j ∈ S then B' j (t j) else 1 := by
          split_ifs with hj
          · exact lintegral_indicator_one (hS j hj)
          · rw [lintegral_one,measure_univ]
        have h₆ : Measurable fun y => if j ∈ S then (t j).indicator (1 : Y → ℝ≥0∞) y else 1 := by
          split_ifs with hj
          · exact measurable_one.indicator (hS j hj)
          · exact measurable_const
        rw [← h₅]
        by_cases hj : j ∈ K
        · simp only [g,hj,ite_true]
          exact h j hj _ h₆
        · simp only [g,hj,ite_false,one_mul]
          rw [h' j hj]
      rw [smul_apply,withDensity_apply _ m,← lintegral_indicator m,lintegral_congr h₃,lintegral_coordinates B _ hg,smul_eq_mul]
      simp_rw [h₄]
      rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.prod_ite_mem,Finset.union_inter_cancel_left,Finset.union_inter_cancel_right,← mul_assoc,ENNReal.inv_mul_cancel h₀ ht,one_mul]
    rw [← h₂,lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h₀ ht,one_mul,lintegral_withDensity_eq_lintegral_mul _ hW hH]
    rfl

end NonparametricBayes.CoordinateTilt
