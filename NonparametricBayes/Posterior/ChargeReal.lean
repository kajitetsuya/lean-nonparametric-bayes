/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.ChargeExtension
public import NonparametricBayes.Posterior.ChargeCDF
public import NonparametricBayes.Posterior.RandomMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # A probability kernel realizing a random charge
GV (2017), Theorem 3.1, pp. 27–28. First obtain a real-line kernel
from rational cuts. On an arbitrary standard Borel space a measurable
retraction transports this kernel back to the original space.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π : Measure Ω}
    [IsFiniteMeasure π]

theorem IsRandomCharge.exists_real_kernel {Z : Set ℝ → Ω → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsRandomCharge π Z μ) :
    ∃ R : Kernel Ω ℝ, IsMarkovKernel R ∧
      ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, Z s ω = (R ω).real s := by
  let f := rationalTrace Z id
  have hf : Measurable f := measurable_rationalTrace h measurable_id
  let R : Kernel Ω ℝ := ⟨fun ω => (stieltjesOfMeasurableRat f hf ω).measure,
    measurable_measure_stieltjesOfMeasurableRat hf⟩
  have hR : IsMarkovKernel R := ⟨fun ω =>
    instIsProbabilityMeasure_stieltjesOfMeasurableRat hf ω⟩
  have he : IsPiSystem (⋃ a : ℚ, {Iic (a:ℝ)}) := by
    have heq : (⋃ a : ℚ, {Iic (a:ℝ)}) = Iic '' (range fun a : ℚ => (a:ℝ)) := by
      ext s
      simp only [mem_iUnion,mem_singleton_iff,mem_image,mem_range]
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a,⟨a,rfl⟩,rfl⟩
      rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    rw [heq]
    exact isPiSystem_image_Iic _
  refine ⟨R,hR,h.extend (R := fun ω => R ω) Real.borel_eq_generateFrom_Iic_rat he ?_⟩
  intro s hs
  obtain ⟨a,ha⟩ := mem_iUnion.mp hs
  rw [mem_singleton_iff.mp ha]
  filter_upwards
      [h.ae_isRatStieltjesPoint_rationalTrace measurable_id,
        h.nonneg _ (measurableSet_Iic (a := (a:ℝ)))]
    with ω hw hn
  change Z (Iic (a:ℝ)) ω =
    ((stieltjesOfMeasurableRat f hf ω).measure (Iic (a:ℝ))).toReal
  rw [measure_stieltjesOfMeasurableRat_Iic,stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint hw]
  exact (ENNReal.toReal_ofReal hn).symm

variable {μ : Measure X} [IsFiniteMeasure μ] {Z : Set X → Ω → ℝ}

theorem IsRandomCharge.exists_kernel_of_retraction (h : IsRandomCharge π Z μ)
    {e : X → ℝ} {g : ℝ → X} (he : Measurable e) (hg : Measurable g) (hi : g ∘ e = id) :
    ∃ R : Kernel Ω X, IsMarkovKernel R ∧
      ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, Z s ω = (R ω).real s := by
  obtain ⟨R,hR,hr⟩ := (h.map he).exists_real_kernel
  let K : Kernel Ω X := R.map g
  have hk : IsMarkovKernel K := ⟨fun ω => by
    change IsProbabilityMeasure (R.map g ω)
    rw [Kernel.map_apply _ hg]
    exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  refine ⟨K,hk,?_⟩
  intro s hs
  have he' := hr _ (hg hs)
  have heq : e ⁻¹' (g ⁻¹' s) = s := by rw [← preimage_comp,hi,preimage_id]
  filter_upwards [he'] with ω hω
  rw [heq] at hω
  rw [hω,measureReal_def,measureReal_def]
  unfold K
  rw [Kernel.map_apply _ hg,Measure.map_apply hg hs]

/-- Measurable version on a standard Borel target. The sample space need
not be complete. Equality is almost sure separately for each event. -/
theorem IsRandomCharge.exists_version [StandardBorelSpace X] [Nonempty X]
    (h : IsRandomCharge π Z μ) :
    ∃ F : Ω → ProbabilityMeasure X, Measurable F ∧
      ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, Z s ω = (F ω : Measure X).real s := by
  obtain ⟨e,he⟩ := exists_measurableEmbedding_real X
  obtain ⟨g,hg,hi⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  obtain ⟨K,hK,hh⟩ := h.exists_kernel_of_retraction he.measurable hg hi
  exact ⟨_,measurable_randomMeasure_of_kernel K,hh⟩

end NonparametricBayes
