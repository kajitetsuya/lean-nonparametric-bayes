/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MixedCoverage

/-! # Coverage failure for both sieve posteriors from explicit budgets
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. The prior leakage is weighted by the hyperprior in the hierarchical case and summed over the search in the empirical case. The local event is common to both posteriors. All bounds hold for a fixed row and use outer probability, so no measurability of the center is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {S : ℕ → Set X} {G : Set ℕ}
    {d : X → X → ℝ} {x : X} {c : Y → X} {L s p : ℝ}

/-- Some good label has too much posterior mass near the center. -/
def localFailure (ρ : ℕ → Measure X) (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X)
    (G : Set ℕ) (d : X → X → ℝ) (c : Y → X) (s p : ℝ) :=
  {y | ∃ i ∈ G, ENNReal.ofReal (p/2) < weightedUpdate (ρ i) (w i y) (ρ i) (inside d (c y) s (S i))}

theorem measurableSet_remainderSet (hS : ∀ i, MeasurableSet (S i)) (i : ℕ) :
    MeasurableSet (remainderSet G S i) := by
  unfold remainderSet
  split
  · exact (hS i).compl
  exact MeasurableSet.univ

theorem weighted_test_le {f : Y → X → ℝ≥0∞} {w : ℕ → ℝ≥0∞} {A : ℕ → Set X}
    {q b : ℝ≥0∞} (hq : q ∈ Ioo (0:ℝ≥0∞) ∞) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hw : Measurable (Function.uncurry f)) (ha : ∀ i, MeasurableSet (A i))
    (hf : ∀ᵐ y ∂P, ∀ i, evidence (ρ i) f y < ∞)
    (hn : ∀ᵐ y ∂P, evidence (mix w ρ) f y < ∞)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ) {u : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : (∫⁻ y, φ y ∂P) ≤ u)
    (hv : ∀ i, (∫⁻ z in A i, ∫⁻ y, (1-φ y)*f y z ∂P ∂ρ i) ≤ v i) :
    P {y | evidence (mix w ρ) f y < b ∨
        q ≤ ∑' i, modelWeights ρ w (f y) i*weightedUpdate (ρ i) (f y) (ρ i) (A i)} ≤
      P {y | evidence (mix w ρ) f y < b} + (u/(1/2) + (∑' i, w i*v i)/((1/2)*q*b)) := by
  let U := (1/2:ℝ≥0∞)*q*b
  have hU : U ≠ 0 := ENNReal.mul_pos
    (ENNReal.mul_pos (by norm_num) hq.1.ne').ne' hb.1.ne' |>.ne'
  have ht : U ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hq.2) hb.2).ne
  let g := weightedLoss ρ w (missWeight φ f) A
  have hm := measurable_miss (w := fun _ => f) (i := 0) hφ hw
  have hi (i) : Measurable (portion (ρ i) (missWeight φ f) (A i)) := hm.lintegral_prod_right
  have hg : Measurable g := Measurable.tsum fun i => measurable_const.mul (hi i)
  have h₁ : P {y | 1/2 ≤ φ y} ≤ u/(1/2) :=
    (meas_ge_le_lintegral_div hφ.aemeasurable (by norm_num) (by norm_num)).trans
      (ENNReal.div_le_div_right hu _)
  have h₂ : P {y | U ≤ g y} ≤ (∑' i, w i*v i)/U := by
    refine (meas_ge_le_lintegral_div hg.aemeasurable hU ht).trans (ENNReal.div_le_div_right ?_ _)
    unfold g weightedLoss
    rw [lintegral_tsum (f := fun i y => w i*portion (ρ i) (missWeight φ f) (A i) y) fun i =>
      (measurable_const.mul (hi i)).aemeasurable]
    refine tsum_le_tsum fun i => ?_
    rw [lintegral_const_mul _ (hi i)]
    exact mul_le_mul' le_rfl
      ((lintegral_portion_eq_lintegral_restrict (w := fun _ => f) (i := i) hφ hw).trans_le (hv i))
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))))
  filter_upwards [hf,hn] with y hy hny h
  rcases lt_or_ge (evidence (mix w ρ) f y) b with h₀|h₀
  · exact Or.inl h₀
  right
  by_cases he : 1/2 ≤ φ y
  · exact Or.inl he
  right
  replace h := h.resolve_left h₀.not_gt
  rw [tsum_modelWeights_eq_weightedLoss ha y hy,ENNReal.le_div_iff_mul_le
    (Or.inl (hb.1.trans_le h₀).ne') (Or.inl hny.ne)] at h
  have hs : (1/2:ℝ≥0∞) ≤ 1-φ y := (ENNReal.sub_half ENNReal.one_ne_top).symm.trans_le
    (tsub_le_tsub_left (le_of_not_ge he) _)
  have hk : g y = (1-φ y)*weightedLoss ρ w f A y := by
    unfold g weightedLoss
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [miss_factor_eq (w := fun _ => f) i y]
    ac_rfl
  change U ≤ g y
  rw [hk]
  unfold U
  rw [mul_assoc]
  exact mul_le_mul' hs ((mul_le_mul' le_rfl h₀).trans h)

theorem hierarchical_failure_le {f : Y → X → ℝ≥0∞} {w : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (F : Y → Measure X) [∀ y, IsProbabilityMeasure (F y)]
    (hb : b ∈ Ioo (0:ℝ≥0∞) ∞) (hw : Measurable (Function.uncurry f))
    (hS : ∀ i, MeasurableSet (S i))
    (hf : ∀ᵐ y ∂P, ∀ i, evidence (ρ i) f y < ∞)
    (hn : ∀ᵐ y ∂P, evidence (mix w ρ) f y < ∞)
    (hm : ∀ m, Measurable (fun z => d z m)) (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ L)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ) {u : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : (∫⁻ y, φ y ∂P) ≤ u)
    (hv : ∀ i, (∫⁻ z in remainderSet G S i, ∫⁻ y, (1-φ y)*f y z ∂P ∂ρ i) ≤ v i) :
    P {y | x ∉ region (weightedUpdate (mix w ρ) (f y) (F y)) d (c y) p L} ≤
      P ({y | L*s < d x (c y)} ∪ localFailure ρ (fun _ => f) S G d c s p) +
      (P {y | evidence (mix w ρ) f y < b} +
        (u/(1/2) + (∑' i, w i*v i)/((1/2)*ENNReal.ofReal (p/2)*b))) := by
  have hq : ENNReal.ofReal (p/2) ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (half_pos hp.1),ENNReal.ofReal_lt_top⟩
  have ht := weighted_test_le (P := P) (ρ := ρ) (w := w) hq hb hw
    (measurableSet_remainderSet (G := G) hS) hf hn hφ hu hv
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ht))
  filter_upwards [hf,hn] with y hy hny hx
  by_cases h₁ : L*s < d x (c y)
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : y ∈ localFailure ρ (fun _ => f) S G d c s p
  · exact Or.inl (Or.inr h₂)
  right
  by_contra hh
  obtain ⟨h₀,hr⟩ := not_or.mp hh
  exact hx (hierarchical_coverage ⟨hb.1.trans_le (le_of_not_gt h₀),hny⟩ hy (F y) (hm _) hp hl
    (le_of_not_gt h₁) (lt_of_not_ge hr) fun i hi => le_of_not_gt fun h => h₂ ⟨i,hi,h⟩)

theorem empirical_failure_le {w : ℕ → Y → X → ℝ≥0∞} {I : Finset ℕ} {j : ℕ} {b : ℝ≥0∞}
    (hj : j ∈ I) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hw : ∀ i ∈ I, Measurable (Function.uncurry (w i)))
    (hS : ∀ i, MeasurableSet (S i))
    (hf : ∀ᵐ y ∂P, ∀ i ∈ I, evidence (ρ i) (w i) y < ∞)
    (hm : ∀ m, Measurable (fun z => d z m)) (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ L)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ) {u : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : (∫⁻ y, φ y ∂P) ≤ u)
    (hv : ∀ i ∈ I, (∫⁻ z in remainderSet G S i, ∫⁻ y, (1-φ y)*w i y z ∂P ∂ρ i) ≤ v i) :
    P {y | ∃ k, best ρ w I y k ∧ x ∉ region (weightedUpdate (ρ k) (w k y) (ρ k)) d (c y) p L} ≤
      P ({y | L*s < d x (c y)} ∪ localFailure ρ w S G d c s p) +
      (P {y | evidence (ρ j) (w j) y < b} +
        (u/(1/2) + (∑ i ∈ I, v i)/((1/2)*ENNReal.ofReal (p/2)*b))) := by
  have hq : ENNReal.ofReal (p/2) ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (half_pos hp.1),ENNReal.ofReal_lt_top⟩
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl (tested_search_le hj hb hq hw
      (fun i _ => measurableSet_remainderSet (G := G) hS i) hf hφ hu hv)))
  rintro y ⟨k,hk,hx⟩
  by_cases h₁ : L*s < d x (c y)
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : y ∈ localFailure ρ w S G d c s p
  · exact Or.inl (Or.inr h₂)
  refine Or.inr ⟨k,hk,le_of_not_gt fun hr => hx ?_⟩
  have hg : k ∈ G := by
    by_contra hg
    rw [remainderSet,ite_eq_right hg,measure_univ] at hr
    exact hr.not_ge (ENNReal.ofReal_le_one.mpr (by linarith [hp.2,hp.1]))
  rw [remainderSet,ite_eq_left hg] at hr
  exact radius_success_mem_region (hm _) hp hl (le_of_not_gt h₁) hr
    (le_of_not_gt fun h => h₂ ⟨k,hg,h⟩)

end NonparametricBayes.SieveCoverage
