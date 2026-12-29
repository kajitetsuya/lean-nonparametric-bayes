/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RestrictedMarginal

/-! # Restricted posterior and conditional-prior decompositions
GV (2017), Theorem 12.8 and its strict specialization, pp. 371–376. Work at a fixed observation and allow arbitrary nuisance spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π₀ : Measure ℝ} [IsFiniteMeasure π₀] {K : Kernel ℝ X} [IsMarkovKernel K]
    {S : Set (ℝ × X)} {L : ℝ × X → ℝ≥0∞} {A : Set ℝ} {p : ℝ → ℝ≥0∞}
    {d : ℝ}

theorem captures_map_fst (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤)
    {M : Measure (ℝ × X)} [IsProbabilityMeasure M]
    (hl : 1-d ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S)) :
    Captures ((weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst) (retained p K A S L)
      ((∫⁻ z, L z ∂(π₀ ⊗ₘ K)).toReal)⁻¹ d := by
  refine captures_map measurable_fst hl (by positivity) ?_
  intro B hB
  rw [measureReal_def,weightedUpdate_apply he ((measurableSet_region hA hS).inter
    (hB.preimage measurable_fst)),← retained_apply hA hS hL hp hπ K hB,
    ENNReal.toReal_div,div_eq_inv_mul,measureReal_def]

omit [IsFiniteMeasure π₀] [IsMarkovKernel K] in
theorem map_update {priorY : Measure Y} {g : Y → ℝ × X} (hg : Measurable g)
    (hπ : priorY.map g = π₀ ⊗ₘ K) (hL : Measurable L)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤) (M : Measure Y) (N : Measure (ℝ × X)) :
    (weightedUpdate priorY (L ∘ g) M).map g = weightedUpdate (π₀ ⊗ₘ K) L N := by
  have hu : (∫⁻ z, (L ∘ g) z ∂priorY) = ∫⁻ z, L z ∂(π₀ ⊗ₘ K) := by
    rw [← hπ,lintegral_map hL hg];rfl
  ext B hB
  rw [Measure.map_apply hg hB,weightedUpdate_apply (hu.symm ▸ he) (hB.preimage hg),hu,
    weightedUpdate_apply he hB,← hπ,Measure.restrict_map hg hB,lintegral_map hL hg,lintegral_map hL hg]
  rfl

omit [IsFiniteMeasure π₀] [IsMarkovKernel K] in
theorem map_weightedUpdate_eq_map_fst {priorY : Measure X} {χ : X → ℝ} (hχ : Measurable χ)
    (hπ : priorY.map (fun z => (χ z,z)) = π₀ ⊗ₘ K)
    {f : X → ℝ≥0∞} (hf : Measurable f) (he : (∫⁻ z, f z ∂priorY) ∈ Ioo 0 ⊤)
    (M : Measure X) (N : Measure (ℝ × X)) :
    (weightedUpdate priorY f M).map χ =
      (weightedUpdate (π₀ ⊗ₘ K) (fun z => f z.2) N).map Prod.fst := by
  have hg : Measurable (fun z => (χ z,z)) := hχ.prodMk measurable_id
  have hf' : Measurable (fun z : ℝ × X => f z.2) := hf.comp measurable_snd
  have he' : (∫⁻ z, f z.2 ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ := by
    rw [← hπ,lintegral_map hf' hg]
    exact he
  rw [← map_update hg hπ hf' he' M N,Measure.map_map measurable_fst hg]
  rfl

end NonparametricBayes.LocalAsymptoticNormality
