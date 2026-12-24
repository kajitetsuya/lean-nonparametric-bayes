/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Distances defined by bounded test functions
Used for Rosa (2026), arXiv:2609.37939v1, Section 2.2, PDF p. 7. A bound for the integrals of continuous functions that are bounded by one extends to measurable functions that are bounded by one. So a bound that does not use a Lipschitz constant is a bound for the total variation distance, and the bounded Lipschitz distance is smaller.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.TestFunctions

variable {S : Type*} [MeasurableSpace S]

/-- The largest difference of integrals over the measurable functions that are bounded by one. For probability measures, it is twice the total variation distance. -/
def gap (μ ν : Measure S) : ℝ := ⨆ φ : {φ : S → ℝ // Measurable φ ∧ ∀ x, abs (φ x) ≤ 1}, abs (∫ x, φ.1 x ∂μ-∫ x, φ.1 x ∂ν)

/-- The bounded Lipschitz distance: the largest difference of integrals over the functions that are bounded by one and have Lipschitz constant one. -/
def lipschitzGap [PseudoEMetricSpace S] (μ ν : Measure S) : ℝ := ⨆ φ : {φ : S → ℝ // LipschitzWith 1 φ ∧ ∀ x, abs (φ x) ≤ 1}, abs (∫ x, φ.1 x ∂μ-∫ x, φ.1 x ∂ν)

variable {μ ν : Measure S} {C : ℝ}

theorem gap_le (hC : 0 ≤ C) (h : ∀ φ : S → ℝ, Measurable φ → (∀ x, abs (φ x) ≤ 1) → abs (∫ x, φ x ∂μ-∫ x, φ x ∂ν) ≤ C) : gap μ ν ≤ C :=
  Real.iSup_le (fun φ => h φ.1 φ.2.1 φ.2.2) hC

theorem gap_nonneg : 0 ≤ gap μ ν := Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_gap [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : S → ℝ} (hφ : Measurable φ) (hb : ∀ x, abs (φ x) ≤ 1) : abs (∫ x, φ x ∂μ-∫ x, φ x ∂ν) ≤ gap μ ν := by
  refine le_ciSup (f := fun φ : {φ : S → ℝ // Measurable φ ∧ ∀ x, abs (φ x) ≤ 1} => abs (∫ x, φ.1 x ∂μ-∫ x, φ.1 x ∂ν)) ⟨μ.real univ+ν.real univ,?_⟩ ⟨φ,hφ,hb⟩
  rintro _ ⟨ψ,rfl⟩
  have h (ρ : Measure S) [IsFiniteMeasure ρ] : abs (∫ x, ψ.1 x ∂ρ) ≤ ρ.real univ := by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := ψ.1) (C := 1) (ae_of_all _ ψ.2.2)
  exact (abs_sub _ _).trans (add_le_add (h μ) (h ν))

/-- The bounded Lipschitz distance is smaller. -/
theorem lipschitzGap_le [PseudoEMetricSpace S] [OpensMeasurableSpace S] [IsFiniteMeasure μ] [IsFiniteMeasure ν] : lipschitzGap μ ν ≤ gap μ ν :=
  Real.iSup_le (fun φ => le_gap φ.2.1.continuous.measurable φ.2.2) gap_nonneg

theorem lipschitzGap_nonneg [PseudoEMetricSpace S] : 0 ≤ lipschitzGap μ ν := Real.iSup_nonneg fun _ => abs_nonneg _

/-- The difference of the probabilities of a set. -/
theorem set_le_gap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set S} (hA : MeasurableSet A) : 2*abs (μ.real A-ν.real A) ≤ gap μ ν := by
  have h (ρ : Measure S) [IsProbabilityMeasure ρ] : ∫ x, (2*A.indicator (fun _ => (1 : ℝ)) x-1) ∂ρ = 2*ρ.real A-1 := by
    rw [integral_sub (((integrable_const 1).indicator hA).const_mul 2) (integrable_const 1),integral_const_mul,integral_indicator_const _ hA]
    simp
  have h₁ := le_gap (μ := μ) (ν := ν) (φ := fun x => 2*A.indicator (fun _ => (1 : ℝ)) x-1) (((measurable_const.indicator hA).const_mul 2).sub_const 1) (fun x => by
    by_cases hx : x ∈ A
    · norm_num [hx]
    · norm_num [hx])
  rw [h,h,show 2*μ.real A-1-(2*ν.real A-1) = 2*(μ.real A-ν.real A) by ring,abs_mul,abs_of_pos two_pos] at h₁
  exact h₁

/-- **From continuous to measurable test functions.** -/
theorem of_continuous [PseudoEMetricSpace S] [BorelSpace S] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ φ : S → ℝ, Continuous φ → (∀ x, abs (φ x) ≤ 1) → abs (∫ x, φ x ∂μ-∫ x, φ x ∂ν) ≤ C)
    {φ : S → ℝ} (hφ : Measurable φ) (hb : ∀ x, abs (φ x) ≤ 1) : abs (∫ x, φ x ∂μ-∫ x, φ x ∂ν) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hi : Integrable φ (μ+ν) := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)
  obtain ⟨g,hg,hgi⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  let k : S → ℝ := fun x => max (-1) (min 1 (g x))
  have hkc : Continuous k := continuous_const.max (continuous_const.min g.continuous)
  have hkb (x : S) : abs (k x) ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hkφ (x : S) : abs (φ x-k x) ≤ ‖φ x-g x‖ := by
    have h₁ : φ x = max (-1) (min 1 (φ x)) := by rw [min_eq_right (abs_le.mp (hb x)).2,max_eq_right (abs_le.mp (hb x)).1]
    rw [Real.norm_eq_abs]
    calc abs (φ x-k x) = abs (max (-1) (min 1 (φ x))-max (-1) (min 1 (g x))) := by rw [← h₁]
      _ ≤ abs (min 1 (φ x)-min 1 (g x)) := (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
      _ ≤ abs (φ x-g x) := (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have ik (ρ : Measure S) [IsFiniteMeasure ρ] : Integrable k ρ := Integrable.of_bound hkc.aestronglyMeasurable 1 (ae_of_all _ hkb)
  have iφ (ρ : Measure S) [IsFiniteMeasure ρ] : Integrable φ ρ := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)
  have h₂ : ∫ x, abs (φ x-k x) ∂(μ+ν) ≤ ε :=
    (integral_mono ((iφ _).sub (ik _)).abs (hi.sub hgi).norm hkφ).trans hg
  have h₇ : ∫ x, abs (φ x-k x) ∂(μ+ν) = ∫ x, abs (φ x-k x) ∂μ+∫ x, abs (φ x-k x) ∂ν := integral_add_measure ((iφ μ).sub (ik μ)).abs ((iφ ν).sub (ik ν)).abs
  rw [h₇] at h₂
  have h₃ (ρ : Measure S) [IsFiniteMeasure ρ] : abs (∫ x, φ x ∂ρ-∫ x, k x ∂ρ) ≤ ∫ x, abs (φ x-k x) ∂ρ := by
    rw [← integral_sub (iφ ρ) (ik ρ)]
    exact abs_integral_le_integral_abs
  have h₄ := abs_le.mp (h₃ μ)
  have h₅ := abs_le.mp (h₃ ν)
  have h₆ := abs_le.mp (h k hkc hkb)
  exact abs_le.mpr ⟨by linarith [h₄.1,h₅.2,h₆.1],by linarith [h₄.2,h₅.1,h₆.2]⟩

end NonparametricBayes.TestFunctions
end
