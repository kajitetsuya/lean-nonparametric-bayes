/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LocalEntropyTest
public import NonparametricBayes.Contraction.Rates

/-! # Posterior rejection from small residual prior mass
GV (2017), Theorems 8.11 and 8.20, pp. 200–202 and 207.
A different fixed reduction of the evidence threshold may be used at
each accuracy. The residual need not be measurable.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsFiniteMeasure π] {P : Measure X}
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_residual_le (hR : IsPosterior π K R) {A : Set Θ}
    (ha : MeasurableSet A) {Z : X → ℝ≥0∞} (hz : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z : ℝ≥0∞} (h₀ : z ≠ 0) (h₁ : z ≠ ∞) :
    (∫⁻ x, R x A ∂P) ≤ P {x | Z x < z} + z⁻¹ * π A := by
  simpa using hR.risk_le ha hz hl (a := fun _ => 0) (b := fun _ => 1)
    measurable_const measurable_const (fun _ => by simp) h₀ h₁

/-- A residual of relative mass δ can be paid at cost δ times the
inverse of the extra constant factor in the evidence level. -/
theorem IsPosterior.risk_relative_le (hR : IsPosterior π K R) {A : Set Θ}
    (ha : MeasurableSet A) {Z : X → ℝ≥0∞} (hz : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {z δ : ℝ≥0∞} (h₀ : z ≠ 0) (h₁ : z ≠ ∞)
    (hm : π A ≤ z * δ) (L : ℝ) :
    (∫⁻ x, R x A ∂P) ≤ P {x | Z x < ENNReal.ofReal (Real.exp (-L)) * z} +
      ENNReal.ofReal (Real.exp L) * δ := by
  have hpos := (ENNReal.ofReal_pos.mpr (Real.exp_pos (-L))).ne'
  apply (hR.risk_residual_le ha hz hl (mul_ne_zero hpos h₀)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁)).trans
  apply add_le_add le_rfl
  refine (mul_le_mul' le_rfl hm).trans_eq ?_
  rw [ENNReal.mul_inv (.inl hpos) (.inr h₀), mul_assoc, ← mul_assoc z⁻¹, ENNReal.inv_mul_cancel h₀ h₁,
    one_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv]

section Limits
variable {ι : Type*} {l : Filter ι} {Y Δ : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Δ i)]
  {p : ∀ i, Measure (Y i)} {k : ∀ i, Kernel (Δ i) (Y i)} [∀ i, IsMarkovKernel (k i)]
  {q : ∀ i, Kernel (Y i) (Δ i)} [∀ i, IsMarkovKernel (q i)]
  {ν : ∀ i, Measure (Δ i)} [∀ i, IsFiniteMeasure (ν i)]

/-- Uniform-in-index tail bounds at each fixed tolerance suffice.
The prior and the residual set can vary along an arbitrary filter. -/
theorem rejects_of_relative_mass (hR : ∀ i, IsPosterior (ν i) (k i) (q i))
    {A : ∀ i, Set (Δ i)} {Z : ∀ i, Y i → ℝ≥0∞}
    (hZ : ∀ i, Measurable (Z i)) (hl : ∀ i, (p i).withDensity (Z i) ≤ k i ∘ₘ ν i)
    {z δ : ι → ℝ≥0∞} (hδ : Tendsto δ l (𝓝 0))
    (hm : ∀ᶠ i in l, z i ∈ Ioo 0 ∞ ∧ ν i (A i) ≤ z i * δ i)
    (ht : ∀ L : ℝ, 1 ≤ L → ∃ t : ℝ, ∀ᶠ i in l,
      p i {x | Z i x < ENNReal.ofReal (Real.exp (-t)) * z i} ≤ ENNReal.ofReal (1/L)) :
    Rejects l p q A := by
  let B := fun i => toMeasurable (ν i) (A i)
  have hb : ∀ i, MeasurableSet (B i) := fun i => measurableSet_toMeasurable _ _
  refine Rejects.mono (rejects_of_mean hb ?_) (.of_forall fun i => subset_toMeasurable _ _)
  apply tendsto_order.mpr
  refine ⟨fun u hu => (not_lt_of_ge bot_le hu).elim, ?_⟩
  intro u hu
  have he : Tendsto (fun L : ℝ => ENNReal.ofReal (1/L)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  obtain ⟨L,hL,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and (he.eventually (gt_mem_nhds hu))).exists
  obtain ⟨t,h₂⟩ := ht L hL
  have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp t)))
    (Or.inr ENNReal.zero_ne_top) hδ (Or.inr ENNReal.ofReal_ne_top)
  have h₃ := (tendsto_const_nhds (x := ENNReal.ofReal (1/L))).add hh
  rw [mul_zero, add_zero] at h₃
  filter_upwards [hm,h₂,h₃.eventually (gt_mem_nhds h₁)] with i hi hi' hi''
  have hB : ν i (B i) ≤ z i * δ i := by simpa [B] using hi.2
  exact lt_of_le_of_lt (((hR i).risk_relative_le (hb i) (hZ i) (hl i) hi.1.1.ne'
    hi.1.2.ne hB t).trans (add_le_add hi' le_rfl)) hi''

end Limits
end NonparametricBayes
