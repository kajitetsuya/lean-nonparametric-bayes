/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SelectedKernel
public import NonparametricBayes.Coverage.SearchTests
public import NonparametricBayes.Coverage.SieveRecentering

/-! # Coverage for all measurable empirical maximizers
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. A test budget controls the selected posterior outside the target shell. A separate small-ball condition controls the lower credible radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P]
    {ρ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)]
    {w : ℕ → Y → X → ℝ≥0∞} {A : ℕ → Set X}

theorem selected_test_failure_le {S : Finset ℕ} {j : ℕ} {p b : ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {f : Y → ℕ} (hf : Measurable f) (hmax : ∀ᵐ y ∂P, best ρ w S y (f y))
    (hj : j ∈ S) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞) (hp : p ∈ Ioo (0:ℝ≥0∞) ∞)
    (ha : ∀ i ∈ S, MeasurableSet (A i))
    (hfin : ∀ᵐ y ∂P, ∀ i ∈ S, evidence (ρ i) (w i) y < ∞)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ) {u : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : (∫⁻ y, φ y ∂P) ≤ u)
    (hv : ∀ i ∈ S, (∫⁻ x in A i, ∫⁻ y, (1-φ y)*w i y x ∂P ∂ρ i) ≤ v i) :
    P {y | p ≤ empirical ρ hw hf y (A (f y))} ≤
      P {y | evidence (ρ j) (w j) y < b} + (u/(1/2) + (∑ i ∈ S, v i)/((1/2)*p*b)) := by
  refine (measure_mono_ae ?_).trans (tested_search_le hj hb hp (fun i _ => hw i) ha hfin hφ hu hv)
  filter_upwards [hmax] with y hy h
  exact ⟨f y,hy,h⟩

variable {d : X → X → ℝ} {x : X} {c : Y → X} {s r L p : ℝ}

theorem radius_success_mem_region {K : Measure X} [IsProbabilityMeasure K] {m : X}
    {S : Set X} (hm : Measurable (fun z => d z m)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : 0 ≤ L) (hx : d x m ≤ L*s)
    (ht : K Sᶜ < ENNReal.ofReal (p/2))
    (hb : K (inside d m s S) ≤ ENNReal.ofReal (p/2)) :
    x ∈ region K d m p L := by
  refine sufficient_coverage hm hp hl hx ?_
  have he : {z | d z m ≤ s} ⊆ Sᶜ ∪ inside d m s S := by
    intro z hz
    by_cases hs : z ∈ S
    · exact Or.inr ⟨hz,hs⟩
    exact Or.inl hs
  have hu := (measure_mono he).trans ((measure_union_le _ _).trans (add_le_add le_rfl hb))
  have hq : 0 ≤ p/2 := half_pos hp.1 |>.le
  have hf := ENNReal.add_lt_add_right (show ENNReal.ofReal (p/2) ≠ ⊤ from ENNReal.ofReal_ne_top) ht
  rw [← ENNReal.ofReal_add hq hq,add_halves] at hf
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp (hu.trans_lt hf)

end NonparametricBayes.SieveCoverage
