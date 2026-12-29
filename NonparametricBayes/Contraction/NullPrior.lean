/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LayerContraction

/-! # Rejecting a prior-null set under an external law
GV (2017), §1.3, pp. 5–8 and Theorem 8.11, pp. 200–202.
No common dominator or simultaneous equality of posterior versions is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem IsPosterior.ae_null_set_eq_zero {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    {P : Measure X} (hp : P ≪ K ∘ₘ π) {A : Set Θ} (ha : MeasurableSet A) (hz : π A = 0) :
    ∀ᵐ x ∂P, R x A = 0 := by
  have h := hR.integrate_eq ha (b := fun _ => 1) measurable_const
  simp [hz] at h
  exact hp.ae_le ((lintegral_eq_zero_iff (R.measurable_coe ha)).mp h)

/-- Positive mass on parameters dominating the truth is enough for
every measurable prior-null sequence to have zero posterior mass eventually
almost surely at each index. -/
theorem rejects_prior_null {ι : Type*} {l : Filter ι} {Θ X : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (X i)}
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {A : ∀ i, Set (Θ i)} (h : ∀ᶠ i in l,
      MeasurableSet (A i) ∧ π i (A i) = 0 ∧ π i {θ | P i ≪ K i θ} ≠ 0) :
    Rejects l P R A := by
  intro δ hδ _
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  symm
  have hh := (hR i).ae_null_set_eq_zero (absolutelyContinuous_bind_of_mass hi.2.2) hi.1 hi.2.1
  apply measure_mono_null _ (ae_iff.mp hh)
  intro x hx he
  exact hδ.not_ge (le_trans hx he.le)

end NonparametricBayes
