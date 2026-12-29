/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Mixtures

/-! # Countable binned density models
GV (2017), §§2.3.2–3, p. 17. Bin shape need not be Euclidean and the mixing
weights need not be deterministic. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I X Ω : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure X} {B : I → Set X}

/-- The density of the normalized restriction to the given bin. -/
def binDensity (ν : Measure X) (B : I → Set X) (x : X) (i : I) : ℝ≥0∞ :=
  (B i).indicator (fun _ => (ν (B i))⁻¹) x

theorem measurable_binDensity (ν : Measure X) (hb : ∀ i, MeasurableSet (B i)) :
    Measurable (Function.uncurry (binDensity ν B)) :=
  measurable_from_prod_countable_left fun i =>
    (measurable_const (a := (ν (B i))⁻¹)).indicator (hb i)

/-- Normalization and joint measurability of the histogram follow without
disjointness. This includes overlapping uniform mixtures. -/
theorem histogram_normalized [SFinite ν] (G : Kernel Ω I) [IsMarkovKernel G]
    (hb : ∀ i, MeasurableSet (B i)) (h : ∀ i, ν (B i) ∈ Ioo 0 ∞) :
    Measurable (Function.uncurry (mixtureDensity G (binDensity ν B))) ∧
      ∀ ω, (∫⁻ x, mixtureDensity G (binDensity ν B) x ω ∂ν) = 1 := by
  have := isMarkovKernel_binKernel h
  have hm := measurable_binDensity ν hb
  exact ⟨measurable_mixtureDensity G hm, lintegral_mixtureDensity_eq_one G (K := binKernel ν B)
    hm (fun ω => .of_forall (binKernel_eq_withDensity_indicator ν hb))⟩

/-- Binning preserves and reflects equality of mixing laws on disjoint bins.
In particular this identifies the law of the bin label from the data law. -/
theorem histogram_injective (ν : Measure X) (B : I → Set X)
    (hb : ∀ i, MeasurableSet (B i)) (hs : Pairwise fun i j => Disjoint (B i) (B j))
    (h : ∀ i, ν (B i) ∈ Ioo 0 ∞) :
    Function.Injective (fun G : Kernel Ω I => binKernel ν B ∘ₖ G) := by
  intro G H he
  have hh (ω) (i) : G ω {i} = H ω {i} := by
    rw [← measure_comp_binKernel_eq_measure_singleton G ν B hb hs h ω i,
        ← measure_comp_binKernel_eq_measure_singleton H ν B hb hs h ω i]
    exact congrArg (fun K : Kernel Ω X => K ω (B i)) he
  ext ω s hsm
  rw [← Measure.tsum_indicator_apply_singleton _ s hsm,
    ← Measure.tsum_indicator_apply_singleton (H ω) s hsm]
  simp_rw [hh]

end NonparametricBayes
