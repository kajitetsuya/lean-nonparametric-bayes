/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Disintegration
public import NonparametricBayes.Divergence.Quadratic

/-!
# Posterior contraction with sieve tests and likelihood moments

GV (2017), Theorems 8.9, 8.12, and 8.19. The finite-sample statement applies
directly to the full experiment, including non-dominated families. Neither sample
independence nor a specific entropy method is part of the theorem.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P]
    {K : Kernel Θ X} [IsMarkovKernel K] {π : Measure Θ} [IsFiniteMeasure π]
    {R : Kernel X Θ} [IsMarkovKernel R]

/-- Testing and evidence in a single bound for any posterior version. The witness
is used only for the lower tail of the evidence, with any positive moment order.
The sieve itself need not be measurable. -/
theorem IsPosterior.risk_le_of_test (hR : IsPosterior π K R)
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {d r v α β : ℝ≥0∞} (hd : d ≠ 0) (hdt : d ≠ ∞) (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hm : d + r ≤ π W) {u D k : ℝ} (hD : 0 < D) (hk : 0 < k)
    (h : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ),
      (kl P (K θ)).toReal ≤ u ∧ centeredLogMoment P (K θ) k hf ≤ v)
    (ht : Testable P K (A ∩ S) α β) :
    (∫⁻ x, R x A ∂P) ≤
      α + ((v / ENNReal.ofReal (D ^ k)) * π W) / r +
      (ENNReal.ofReal (Real.exp (-(u + D))) * d)⁻¹ * (β * π A + π Sᶜ) := by
  obtain ⟨a, ha, hle, hsize, hmiss⟩ := ht
  let b := fun x => 1 - a x
  have hb : Measurable b := measurable_const.sub ha
  have hsplit : ∀ x, 1 ≤ a x + b x := fun x => (add_tsub_cancel_of_le (hle x)).ge
  let c := ENNReal.ofReal (Real.exp (-(u+D)))
  have hz : c * d ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hd
  have hzt : c * d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdt
  apply (hR.risk_le hA (measurable_ratio P K).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind P K π) ha hb hsplit hz hzt).trans
  refine add_le_add (add_le_add hsize ?_) (mul_le_mul' le_rfl ?_)
  · apply (ENNReal.le_div_iff_mul_le (.inl hr) (.inl hrt)).mpr
    rw [mul_comm]
    apply (evidence_failure_mul_le P (measurable_ratio P K) hm c).trans
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hW] with θ hθ
    obtain ⟨hf, hu, hv⟩ := h θ hθ
    apply le_trans _
        ((measure_setOf_lt_le_centeredLogMoment hf hu hD hk).trans (ENNReal.div_le_div_right hv _))
    apply measure_mono_ae
    filter_upwards [ratio_ae P K θ] with x hx using fun hx' => lt_of_eq_of_lt hx.symm hx'
  · calc
      _ ≤ ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hA] with θ hθ
        by_cases hs : θ ∈ S
        · exact (hmiss θ ⟨hθ, hs⟩).trans le_self_add
        rw [indicator_of_mem (mem_compl hs), Pi.one_apply]
        exact (lintegral_mono (μ := K θ) (f := b) (g := fun _ => 1)
          (fun _ => tsub_le_self)).trans (by simp)
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        exact add_le_add le_rfl ((setLIntegral_le_lintegral A _).trans
          (lintegral_indicator_one_le _))

end NonparametricBayes
