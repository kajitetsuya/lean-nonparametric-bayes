/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.WeightedLayers

/-! # Removing residual mass for general weighted updates
GV (2017), Theorem 8.36(iii), pp. 220–221. The residual is paid at
its actual integrated sampling mass. The information level need not diverge.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem tilted_rejects_off_sieve {I : Type*} {l : Filter I}
    {Θ X : I → Type*} [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {w : ∀ i, X i → Θ i → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (F : ∀ i, Kernel (X i) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    {A W : ∀ i, Set (Θ i)} (ha : ∀ i, MeasurableSet (A i))
    {v : I → ℝ} {δ : I → ℝ≥0∞} (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ v i ∧ MeasurableSet (W i) ∧ π i (W i) ≠ 0 ∧
      (∀ᵐ x ∂P i, (∫⁻ θ, w i x θ ∂π i) < ∞) ∧
      (∀ θ ∈ W i, LogWeightBudget (P i) (fun x => w i x θ) (v i) (ENNReal.ofReal (v i))) ∧
      (∫⁻ θ in A i, ∫⁻ x, w i x θ ∂P i ∂π i) ≤ layerDecay (2*v i) * π i (W i) * δ i) :
    Rejects l P (fun i => updateKernel (π i) (w i) (hw i) (F i)) A := by
  apply rejects_of_mean ha
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  have he : Tendsto (fun L : ℝ => ENNReal.ofReal (1/L)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  obtain ⟨L,hL,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and (he.eventually (gt_mem_nhds hu))).exists
  have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp L)))
    (Or.inr ENNReal.zero_ne_top) hδ (Or.inr ENNReal.ofReal_ne_top)
  have ht := (tendsto_const_nhds (x := ENNReal.ofReal (1/L))).add hh
  rw [mul_zero,add_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds h₁)] with i hi hi'
  obtain ⟨hv,hW,hp,hf,hm,ho⟩ := hi
  exact (lintegral_measure_updateKernel_le_one (hw i) (F i) hf (ha i) hW hp hv hm ho hL).trans_lt
      hi'

end NonparametricBayes
