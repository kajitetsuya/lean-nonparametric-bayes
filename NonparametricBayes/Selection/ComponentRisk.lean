/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.GeometricRisk

/-! # Conditional risk for a countable mixture of priors
GV (2017), Theorem 10.3 and (10.11), pp. 274–275. The
components may overlap. A single rejection test is used
with the actual prior mass from each component on each cell.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X I J : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Countable I] [Countable J]
    {P : Measure X} {K : Kernel Θ X} [IsMarkovKernel K]
    {π : Measure Θ} [IsFiniteMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_components_le (hR : IsPosterior π K R)
    {ν : I → Measure Θ} (hπ : π = Measure.sum ν)
    {A : Set Θ} (hA : MeasurableSet A)
    {Z : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    {B : I → Set Θ} (hB : ∀ i, MeasurableSet (B i))
    (U : I → J → Set Θ) (hU : ∀ i j, MeasurableSet (U i j))
    (hc : ∀ i, A ⊆ B i ∪ ⋃ j, U i j) {α β : I → J → ℝ≥0∞}
    (h : ∀ i j, Testable P K (U i j) (α i j) (β i j)) :
    (∫⁻ x, R x A ∂P) ≤ (∑' i, ∑' j, α i j) + P {x | Z x < z} +
      z⁻¹ * ((∑' i, ν i (B i)) + ∑' i, ∑' j, β i j * ν i (U i j)) := by
  obtain ⟨φ,hm,hb,ha,hβ⟩ := exists_simultaneous_tests
    (U := fun ij : I × J => U ij.1 ij.2)
    (α := fun ij => α ij.1 ij.2) (β := fun ij => β ij.1 ij.2)
    (P := P) (Q := K) (fun ij => h ij.1 ij.2)
  rw [tsum_prod] at ha
  refine (hR.risk_le hA hZ hl hm (measurable_const.sub hm)
    (fun x => (add_tsub_cancel_of_le (hb x)).ge) hz ht).trans ?_
  refine add_le_add (add_le_add ha le_rfl) (mul_le_mul' le_rfl ?_)
  rw [hπ,Measure.restrict_sum _ hA,lintegral_sum_measure,← tsum_add]
  refine tsum_le_tsum fun i =>
    integrated_cover_miss_le (hc i) (hB i) (hU i) ?_ (fun j => hβ (i,j))
  intro θ _
  exact (lintegral_mono (g := fun _ => 1) fun _ => tsub_le_self).trans_eq (by simp)

omit [Countable I] in
theorem tsum_le {p : I → ℝ≥0∞} (hp : ∑' i, p i ≤ 1)
    {r : ℝ≥0∞} {f : I → ℕ → ℝ≥0∞} (h : ∀ i j, f i j ≤ p i * r^(j+1)) :
    (∑' i, ∑' j, f i j) ≤ r*(1-r)⁻¹ := by
  refine (tsum_le_tsum fun i => tsum_le_tsum (h i)).trans ?_
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul' hp le_rfl).trans_eq (one_mul _)

theorem IsPosterior.risk_model_layers_le (hR : IsPosterior π K R)
    {ν : I → Measure Θ} (hπ : π = Measure.sum ν)
    {A : Set Θ} (hA : MeasurableSet A)
    {Z : X → ℝ≥0∞} (hZ : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    {B : I → Set Θ} (hB : ∀ i, MeasurableSet (B i))
    (U : I → ℕ → Set Θ) (hU : ∀ i j, MeasurableSet (U i j))
    (hc : ∀ i, A ⊆ B i ∪ ⋃ j, U i j) {α β : I → ℕ → ℝ≥0∞}
    (h : ∀ i j, Testable P K (U i j) (α i j) (β i j))
    {p : I → ℝ≥0∞} (hp : ∑' i, p i ≤ 1)
    {r s L : ℝ≥0∞} (h₁ : ∀ i j, α i j ≤ p i * r^(j+1))
    (h₂ : ∀ i j, β i j * ν i (U i j) ≤ z * L * (p i * s^(j+1))) :
    (∫⁻ x, R x A ∂P) ≤ r*(1-r)⁻¹ + P {x | Z x < z} +
      (z⁻¹ * (∑' i, ν i (B i)) + L * (s*(1-s)⁻¹)) := by
  refine (hR.risk_components_le hπ hA hZ hl hz ht hB U hU hc h).trans ?_
  rw [mul_add]
  refine add_le_add (add_le_add (tsum_le hp h₁) le_rfl) (add_le_add le_rfl ?_)
  apply (mul_le_mul' le_rfl (tsum_le_tsum fun i => tsum_le_tsum (h₂ i))).trans
  simp_rw [ENNReal.tsum_mul_left]
  rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul]
  rw [ENNReal.tsum_geometric_add_one,ENNReal.tsum_mul_right]
  exact mul_le_mul' le_rfl ((mul_le_mul' hp le_rfl).trans_eq (one_mul _))

end NonparametricBayes
