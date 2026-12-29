/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.RestrictedRisk

/-! # A common-event version of hierarchical and variational contraction
Nieman and Szabó, arXiv:2504.03321v1, Theorems 1 and 2,
PDF pp. 7–8. The two conclusions use the same data event.
The comparison law may vary with the observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem common_event_selection
    {I : Type*} {l : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {prior : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (prior i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {Q S R V : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (Q i)]
    [∀ i, IsMarkovKernel (S i)] [∀ i, IsMarkovKernel (R i)] [∀ i, IsMarkovKernel (V i)]
    (hR : ∀ i, IsPosterior (prior i) (K i) (R i))
    {t u : I → ℝ} {A : ∀ i, Set (Θ i)} {G : ∀ i, Set (X i)}
    (ha : ∀ i, MeasurableSet (A i)) (hg : ∀ᶠ i in l, MeasurableSet (G i))
    (ht : Tendsto t l atTop) (hu : ∀ᶠ i in l, 0 ≤ u i)
    (he : Tendsto (fun i => P i (G i)ᶜ) l (𝓝 0))
    (hcost : Tendsto (fun i => u i/t i) l (𝓝 0))
    (hkl : Tendsto (fun i => (∫⁻ x, klDiv (Q i x) (S i x) ∂P i) / ENNReal.ofReal (t i))
      l (𝓝 0))
    (hsel : ∀ᶠ i in l, ∀ᵐ x ∂(P i).restrict (G i), ∃ z : ℝ≥0∞, z ∈ Ioo (0:ℝ≥0∞) ∞ ∧
      variationalValue (Q i x) (z • R i x) ≤ variationalValue (V i x) (z • R i x) ∧
      ENNReal.ofReal (exp (-u i)) • S i x ≤ R i x)
    (htest : ∀ᶠ i in l, ∃ (b : ℝ) (D : Set (Θ i)) (φ : X i → ℝ≥0∞),
      ENNReal.ofReal (exp (-b)) • (P i).restrict (G i) ≤ K i ∘ₘ prior i ∧
      prior i Dᶜ ≤ ENNReal.ofReal (exp (-(b+t i))) ∧ Measurable φ ∧
      (∀ x, φ x ≤ 1) ∧ (∫⁻ x in G i, φ x ∂P i) ≤ ENNReal.ofReal (exp (-(t i))) ∧
      ∀ θ ∈ A i ∩ D, (∫⁻ x in G i, 1-φ x ∂K i θ) ≤ ENNReal.ofReal (exp (-(b+t i)))) :
    (∀ᶠ i in l, (∫⁻ x in G i, R i x (A i) ∂P i) ≤ ENNReal.ofReal (3*exp (-(t i)))) ∧
    Tendsto (fun i => ∫⁻ x, V i x (A i) ∂P i) l (𝓝 0) := by
  have hr : ∀ᶠ i in l, (∫⁻ x in G i, R i x (A i) ∂P i) ≤ ENNReal.ofReal (3*exp (-(t i))) := by
    filter_upwards [htest,hg] with i hi hgi
    obtain ⟨b,D,φ,hb,hD,hm,hφ,h₁,h₂⟩ := hi
    exact (hR i).exponential_event_le (ha i) hgi hb hD hm hφ h₁ h₂
  exact ⟨hr,tendsto_variational_selection ha hg ht hu he hcost hkl (by norm_num) hr hsel⟩

end NonparametricBayes
