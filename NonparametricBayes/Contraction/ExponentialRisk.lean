/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ExponentialEvidence
public import NonparametricBayes.Contraction.Strong

/-! # Exponential posterior risks for independent observations
GV (2017), Theorem 8.9 and Problems 8.6–8.8, pp. 197–198 and 230.
The witness may have unbounded likelihood ratios. The theorem uses a
half-mass reserve with all constants displayed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- If the prior reserve is half the mass, the failure term is at most twice
the average likelihood tail budget. The miss budget also allows an untested
part of the alternative. -/
theorem IsPosterior.risk_exp_product_le {ι Θ : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (∀ i, X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : Measure Θ} [IsProbabilityMeasure π] {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]
    {R : Kernel (∀ i, X i) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    (hK : ∀ θ ∈ W, K θ = Measure.pi (q θ))
    {r β : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ∞) (hw : r+r = π W)
    {δ t b : ℝ} (hδ : 0 < δ) {z : ι → ℝ}
    (hm : ∀ θ ∈ W, ∀ i, P i ≪ q θ i ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr (P i) (q θ i) x)) ∂P i) ≤
        ENNReal.ofReal (Real.exp (z i)))
    (hmargin : (∑ i, z i) + b ≤ δ*t)
    (hs : β + π Sᶜ ≤ ENNReal.ofReal (Real.exp (-t)) * r * ENNReal.ofReal (Real.exp (-b)))
    (ht : Testable (Measure.pi P) K (A ∩ S) (ENNReal.ofReal (Real.exp (-b))) β) :
    (∫⁻ x, R x A ∂Measure.pi P) ≤ 4 * ENNReal.ofReal (Real.exp (-b)) := by
  let u := ENNReal.ofReal (Real.exp (-b))
  let d := ENNReal.ofReal (Real.exp (-t)) * r
  have hd : d ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hr
  have hdt : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrt
  obtain ⟨a, ha, hle, hsize, hmiss⟩ := ht
  let g := fun x => 1 - a x
  have hg : Measurable g := measurable_const.sub ha
  have hsplit : ∀ x, 1 ≤ a x + g x := fun x => (add_tsub_cancel_of_le (hle x)).ge
  have hfail := evidence_exp_product_le q hW hK hw.le hδ hm t
  have hf : Measure.pi P {x | (∫⁻ θ, ratio (Measure.pi P) K x θ ∂π) < d} ≤ u+u := by
    apply (ENNReal.mul_le_mul_iff_right hr hrt).mp
    apply hfail.trans
    rw [← hw, mul_add, mul_add r u u, mul_comm r u]
    have he : ENNReal.ofReal (Real.exp ((∑ i, z i) - δ*t)) ≤ u :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    exact add_le_add (mul_le_mul' he le_rfl) (mul_le_mul' he le_rfl)
  have hi : (∫⁻ θ in A, ∫⁻ x, g x ∂K θ ∂π) ≤ d * u := by
    calc
      _ ≤ ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hA] with θ hθ
        by_cases h : θ ∈ S
        · exact (hmiss θ ⟨hθ, h⟩).trans le_self_add
        rw [indicator_of_mem (mem_compl h), Pi.one_apply]
        exact (lintegral_mono (μ := K θ) (f := g) (g := fun _ => 1)
          (fun _ => tsub_le_self)).trans (by simp)
      _ ≤ β + π Sᶜ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        exact add_le_add ((mul_le_mul' le_rfl prob_le_one).trans (mul_one _).le)
          ((setLIntegral_le_lintegral A _).trans (lintegral_indicator_one_le _))
      _ ≤ _ := hs
  have hlast := mul_le_mul' (le_refl d⁻¹) hi
  rw [← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul] at hlast
  apply (hR.risk_le hA (measurable_ratio _ _).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind _ _ _) ha hg hsplit hd hdt).trans
  apply (add_le_add (add_le_add hsize hf) hlast).trans
  change u + (u + u) + u ≤ 4 * u
  exact le_of_eq (by ring)

end NonparametricBayes
