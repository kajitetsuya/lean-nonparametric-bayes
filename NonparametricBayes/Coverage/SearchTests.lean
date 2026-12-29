/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.EvidenceSearch
public import NonparametricBayes.Testing.CountableTests

/-! # Simultaneous control of selected-model tails by tests
Rousseau and Szabó, arXiv:1609.05067v4, Assumptions A2–A3, PDF pp. 8–9 and Appendix B.3, p. 68. A single rejection probability is paid across all labels. Only the integrated miss terms are summed over the search.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open Finset

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → Y → X → ℝ≥0∞}
    {φ : Y → ℝ≥0∞} {A : ℕ → Set X}

def missWeight (φ : Y → ℝ≥0∞) (w : Y → X → ℝ≥0∞) (y : Y) (x : X) :=
  (1-φ y)*w y x

theorem measurable_miss {i : ℕ} (hφ : Measurable φ)
    (hw : Measurable (Function.uncurry (w i))) :
    Measurable (Function.uncurry (missWeight φ (w i))) :=
  (measurable_const.sub (hφ.comp measurable_fst)).mul hw

omit [∀ i, IsProbabilityMeasure (ρ i)] [MeasurableSpace Y] in
theorem miss_factor_eq (i : ℕ) (y : Y) :
    portion (ρ i) (missWeight φ (w i)) (A i) y =
    (1-φ y)*portion (ρ i) (w i) (A i) y :=
  lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

theorem lintegral_portion_eq_lintegral_restrict {i : ℕ} (hφ : Measurable φ)
    (hw : Measurable (Function.uncurry (w i))) :
    (∫⁻ y, portion (ρ i) (missWeight φ (w i)) (A i) y ∂P) =
      ∫⁻ x in A i, ∫⁻ y, (1-φ y)*w i y x ∂P ∂ρ i := by
  unfold portion
  exact lintegral_lintegral_swap (measurable_miss hφ hw).aemeasurable

theorem tested_search_le {S : Finset ℕ} {b p : ℝ≥0∞} {j : ℕ}
    (hj : j ∈ S) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞) (hp : p ∈ Ioo (0:ℝ≥0∞) ∞)
    (hw : ∀ i ∈ S, Measurable (Function.uncurry (w i)))
    (ha : ∀ i ∈ S, MeasurableSet (A i))
    (hf : ∀ᵐ y ∂P, ∀ i ∈ S, evidence (ρ i) (w i) y < ∞)
    (hφ : Measurable φ) {u : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : (∫⁻ y, φ y ∂P) ≤ u)
    (hv : ∀ i ∈ S, (∫⁻ x in A i, ∫⁻ y, (1-φ y)*w i y x ∂P ∂ρ i) ≤ v i) :
    P {y | ∃ k, best ρ w S y k ∧ p ≤ weightedUpdate (ρ k) (w k y) (ρ k) (A k)} ≤
      P {y | evidence (ρ j) (w j) y < b} + (u/(1/2) + (∑ i ∈ S, v i)/((1/2)*p*b)) := by
  let U := (1/2:ℝ≥0∞)*p*b
  have hU : U ≠ 0 := ENNReal.mul_pos
    (ENNReal.mul_pos (by norm_num) hp.1.ne').ne' hb.1.ne' |>.ne'
  have ht : U ≠ ⊤ := (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) hp.2) hb.2).ne
  let g := fun i => portion (ρ i) (missWeight φ (w i)) (A i)
  have h₁ : P {y | 1/2 ≤ φ y} ≤ u/(1/2) := by
    refine (meas_ge_le_lintegral_div hφ.aemeasurable (by norm_num) (by norm_num)).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' hu le_rfl
  have h₂ : P (⋃ i ∈ S, {y | U ≤ g i y}) ≤ (∑ i ∈ S, v i)/U := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hg : Measurable (g i) := (measurable_miss hφ (hw i hi)).lintegral_prod_right
    refine (meas_ge_le_lintegral_div hg.aemeasurable hU ht).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul' ((lintegral_portion_eq_lintegral_restrict hφ (hw i hi)).trans_le (hv i hi))
        le_rfl
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))))
  filter_upwards [hf] with y hy h
  obtain ⟨k,hk,hu'⟩ := h
  rcases lt_or_ge (evidence (ρ j) (w j) y) b with h₀|h₀
  · exact Or.inl h₀
  right
  by_cases he : 1/2 ≤ φ y
  · exact Or.inl he
  refine Or.inr (mem_iUnion₂.mpr ⟨k,hk.1,?_⟩)
  change U ≤ portion (ρ k) (missWeight φ (w k)) (A k) y
  have hs : (1/2:ℝ≥0∞) ≤ 1-φ y := by
    exact (ENNReal.sub_half ENNReal.one_ne_top).symm.trans_le
      (tsub_le_tsub_left (le_of_not_ge he) _)
  rw [miss_factor_eq]
  unfold U
  rw [mul_assoc]
  exact mul_le_mul' hs (le_portion hk hj hb h₀ (hy k hk.1) (ha k hk.1) hu')

end NonparametricBayes.SieveCoverage
