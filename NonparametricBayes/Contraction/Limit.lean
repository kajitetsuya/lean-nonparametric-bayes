/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Contraction

/-!
# General contraction along a filter

GV (2017), Definition 8.1 and Theorem 8.9. A single index can represent a
sample size, a design, a true parameter, or all three. The witness and the
moment order are allowed to vary. Only eventual bounds are needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]

/-- The alternative need only have a measurable envelope A. Every posterior
version contracts when the three error terms vanish. The threshold C is fixed,
whereas the conclusion quantifies over every diverging sequence. -/
theorem contracts_of_tests_and_moments
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {loss : ∀ i, Θ i → ℝ≥0∞} {rate : ι → ℝ≥0∞} {C : ℝ}
    (hrate : ∀ᶠ i in l, rate i ∈ Ioo 0 ∞)
    (A S W : ∀ i, Set (Θ i)) (hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ᶠ i in l, {θ | ENNReal.ofReal C * rate i < loss i θ} ⊆ A i)
    (d r v α β : ι → ℝ≥0∞) (u D k : ι → ℝ)
    (hprior : ∀ᶠ i in l, MeasurableSet (W i) ∧ d i ∈ Ioo 0 ∞ ∧ r i ∈ Ioo 0 ∞ ∧
      d i + r i ≤ π i (W i))
    (hm : ∀ᶠ i in l, 0 < D i ∧ 0 < k i ∧ ∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ),
      (kl (P i) (K i θ)).toReal ≤ u i ∧ centeredLogMoment (P i) (K i θ) (k i) hf ≤ v i)
    (ht : ∀ᶠ i in l, Testable (P i) (K i) (A i ∩ S i) (α i) (β i))
    (herr : Tendsto (fun i => α i + ((v i / ENNReal.ofReal (D i ^ k i)) * π i (W i)) / r i +
      (ENNReal.ofReal (Real.exp (-(u i + D i))) * d i)⁻¹ *
        (β i * π i (A i) + π i ((S i)ᶜ))) l (𝓝 0)) :
    Contracts l P R loss rate := by
  apply contracts_of_fixed (C := C) hrate
  refine Rejects.mono (A := A) (rejects_of_mean hA ?_) hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hprior, hm, ht] with i hp hi htest
  obtain ⟨hW, hd, hr, hw⟩ := hp
  exact (hR i).risk_le_of_test (hA i) hW hd.1.ne' hd.2.ne hr.1.ne' hr.2.ne hw
    hi.1 hi.2.1 hi.2.2 htest

end NonparametricBayes
