/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RarePrefix
public import NonparametricBayes.Consistency.Countable

/-! # Compatibility under arbitrary posterior versions
Rosa, arXiv:2512.20503v1, Theorem 3. A countable label is ruled out on any measurable
event impossible under that label. Full predictive domination
follows if every truth trajectory can be reproduced by a label
of positive prior mass, even a trajectory-dependent label.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

variable {Θ X Ω : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace X] [MeasurableSpace Ω]
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    {P : Measure Ω} {y : Ω → X} {g : Θ → Ω → X}

theorem atom_average_le (hR : IsPosterior prior K R) {A : Set Θ} (ha : MeasurableSet A)
    (j : Θ) :
    prior {j} * (∫⁻ x, R x A ∂K j) ≤ prior A := by
  have hv := hR.integrate_eq ha (measurable_const (a := (1:ℝ≥0∞)))
  simp only [mul_one,lintegral_one,measure_univ,Measure.restrict_apply_univ] at hv
  rw [Measure.lintegral_bind K.aemeasurable (R.measurable_coe ha).aemeasurable] at hv
  rw [← hv]
  have h := setLIntegral_le_lintegral (μ := prior) {j}
    (fun i => ∫⁻ x, R x A ∂K i)
  rwa [Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac] at h

theorem ae_measure_singleton_eq_zero (hR : IsPosterior prior K R) (j : Θ)
    {D : Set X} (hd : MeasurableSet D) (hz : K j D = 0) :
    ∀ᵐ x ∂(K ∘ₘ prior), x ∈ D → R x {j} = 0 := by
  have h := hR.integrate_eq (measurableSet_singleton j)
    (show Measurable (D.indicator (1 : X → ℝ≥0∞)) from measurable_const.indicator hd)
  rw [Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac,
    lintegral_indicator_one hd,hz,smul_zero] at h
  have he := (lintegral_eq_zero_iff
    ((R.measurable_coe (measurableSet_singleton j)).mul (measurable_const.indicator hd))).mp h
  filter_upwards [he] with x hx hu
  simpa [hu] using hx

omit [MeasurableSingletonClass Θ] [IsProbabilityMeasure prior] [IsMarkovKernel K] in
theorem absolutelyContinuous_map [Countable Θ] (hy : Measurable y) (hg : ∀ j, Measurable (g j))
    (hk : ∀ j, K j = P.map (g j)) (hp : ∀ j, prior {j} ≠ 0)
    (h : ∀ᵐ x ∂P, ∃ j, g j x = y x) :
    P.map y ≪ K ∘ₘ prior := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hz
  rw [Measure.bind_apply hS K.aemeasurable,lintegral_eq_zero_iff (K.measurable_coe hS)] at hz
  have he (j) : P (g j ⁻¹' S) = 0 := by
    have hu : K j S = 0 := by
      by_contra hn
      exact hp j (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hz))
    rwa [hk,Measure.map_apply (hg j) hS] at hu
  rw [Measure.map_apply hy hS]
  refine measure_mono_null ?_ (measure_union_null (ae_iff.mp h) (measure_iUnion_null he))
  intro x hx
  by_cases hu : ∃ j, g j x = y x
  · obtain ⟨j,hj⟩ := hu
    exact Or.inr (mem_iUnion.mpr ⟨j,show g j x ∈ S by rwa [hj]⟩)
  exact Or.inl hu

end NonparametricBayes.UnseenBasis
