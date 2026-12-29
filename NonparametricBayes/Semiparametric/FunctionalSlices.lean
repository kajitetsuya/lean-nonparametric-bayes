/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SeparatedInputs

/-! # Conversion from a functional experiment by graph disintegration
GV (2017), Theorem 12.8, pp. 371–373. A fixed version of the conditional prior determines the fibers used for transport. No normalization of a zero-probability fiber is inferred.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure X}
    {π₀ : Measure ℝ} [IsFiniteMeasure π₀] {K : Kernel ℝ X} [IsMarkovKernel K]
    {χ : X → ℝ} {f : X → ℝ≥0∞} {Λ : Measure Y} {g : Y → ℝ≥0∞}
    {M : Measure X} {N : Measure (ℝ × X)}

/-- The kernel `K` is the conditional prior given the functional `χ`, whose marginal prior is
`π₀`. -/
def GraphPrior (ρ : Measure X) (χ : X → ℝ) (π₀ : Measure ℝ) [IsFiniteMeasure π₀]
    (K : Kernel ℝ X) [IsMarkovKernel K] :=
  ρ.map (fun z => (χ z,z)) = π₀ ⊗ₘ K

theorem graphPrior (ρ : Measure X) [IsFiniteMeasure ρ] [StandardBorelSpace X] [Nonempty X]
    (hχ : Measurable χ) : ∃ K : Kernel ℝ X, ∃ _ : IsMarkovKernel K,
      GraphPrior ρ χ (ρ.map χ) K := by
  let J := ρ.map (fun z => (χ z,z))
  have he : J.fst = ρ.map χ := by
    unfold J
    rw [Measure.fst,Measure.map_map measurable_fst (show Measurable (fun z => (χ z,z)) from hχ.prodMk measurable_id)]
    rfl
  refine ⟨J.condKernel,inferInstance,?_⟩
  have hu := J.disintegrate J.condKernel
  rw [he] at hu
  exact hu.symm

theorem GraphPrior.validRow_map_weightedUpdate (h : GraphPrior ρ χ π₀ K) (hχ : Measurable χ)
    (hf : Measurable f)
    (he : (∫⁻ z, f z ∂ρ) ∈ Ioo 0 ⊤) (hg : Measurable g)
    (hv : (∫⁻ z, g z ∂Λ) ∈ Ioo 0 ⊤) (M : Measure X) (N : Measure (ℝ × X)) :
    ValidRow π₀ K ((weightedUpdate ρ f M).map χ) N (fun z => f z.2) Λ g := by
  have hl : Measurable (fun z : ℝ × X => f z.2) := hf.comp measurable_snd
  refine ⟨hl,hg,?_,hv,map_weightedUpdate_eq_map_fst hχ h hf he M N⟩
  unfold GraphPrior at h
  rw [← h,lintegral_map hl (show Measurable (fun z => (χ z,z)) from hχ.prodMk measurable_id)]
  exact he

theorem GraphPrior.restriction_eq (h : GraphPrior ρ χ π₀ K) (hχ : Measurable χ) (hf : Measurable f)
    (he : (∫⁻ z, f z ∂ρ) ∈ Ioo 0 ⊤) (M : Measure X) (N : Measure (ℝ × X))
    {A : Set ℝ} {B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hB : ∀ z ∈ B, χ z ∈ A) :
    (weightedUpdate (π₀ ⊗ₘ K) (fun z => f z.2) N).real (region A (univ ×ˢ B)) =
      (weightedUpdate ρ f M).real B := by
  let T := fun z => (χ z,z)
  have ht : Measurable T := hχ.prodMk measurable_id
  have hl : Measurable (fun z : ℝ × X => f z.2) := hf.comp measurable_snd
  have hu : (∫⁻ z, f z.2 ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ := by
    rw [← show ρ.map T = π₀ ⊗ₘ K from h,lintegral_map hl ht]
    exact he
  have heq : T ⁻¹' region A (univ ×ˢ B) = B := by
    ext z
    exact ⟨fun h => h.1.2,fun h => ⟨⟨mem_univ _,h⟩,hB _ h⟩⟩
  rw [← map_update ht h hl hu M N,measureReal_def,
    Measure.map_apply ht (measurableSet_region ha (MeasurableSet.univ.prod hb)),heq]
  rfl

end NonparametricBayes.LocalAsymptoticNormality
