/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HigherEvidence
public import NonparametricBayes.Testing.Cover
public import NonparametricBayes.Contraction.Disintegration

/-! # Risk at a supplied evidence threshold
GV (2017), (8.7) and Theorem 8.9, pp. 197–198. The two error terms
remain separate from the lower-tail probability. No summability or
independence is needed here.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

theorem IsPosterior.risk_at_threshold_le {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {A S : Set Θ} (ha : MeasurableSet A)
    {α β d u v : ℝ≥0∞} (hd : d ≠ 0) (hdt : d ≠ ∞)
    (hf : P {x | (∫⁻ θ, ratio P K x θ ∂π) < d} ≤ v)
    (hs : β + π Sᶜ ≤ d*u) (ht : Testable P K (A ∩ S) α β) :
    (∫⁻ x, R x A ∂P) ≤ α + v + u := by
  obtain ⟨a,hm,hle,hsize,hmiss⟩ := ht
  let g := fun x => 1 - a x
  have hg : Measurable g := measurable_const.sub hm
  have hsplit : ∀ x, 1 ≤ a x + g x := fun x => (add_tsub_cancel_of_le (hle x)).ge
  apply (hR.risk_le ha (measurable_ratio _ _).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind _ _ _) hm hg hsplit hd hdt).trans
  refine add_le_add (add_le_add hsize hf) ?_
  have hi : (∫⁻ θ in A, ∫⁻ x, g x ∂K θ ∂π) ≤ d * u := by
    calc
      _ ≤ ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ha] with θ hθ
        by_cases h : θ ∈ S
        · exact (hmiss θ ⟨hθ,h⟩).trans le_self_add
        rw [indicator_of_mem (mem_compl h),Pi.one_apply]
        exact (lintegral_mono (μ := K θ) (f := g) (g := fun _ => 1)
          (fun _ => tsub_le_self)).trans (by simp)
      _ ≤ β + π Sᶜ := by
        rw [lintegral_add_left measurable_const,setLIntegral_const]
        exact add_le_add ((mul_le_mul' le_rfl prob_le_one).trans (mul_one _).le)
          ((setLIntegral_le_lintegral A _).trans (lintegral_indicator_one_le _))
      _ ≤ _ := hs
  have hlast := mul_le_mul' (le_refl d⁻¹) hi
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hdt,one_mul] at hlast

theorem evidence_budget_le {L t : ℝ} {m : ℝ≥0∞} (hm : ENNReal.ofReal (Real.exp (-L)) ≤ m) :
    ENNReal.ofReal (Real.exp (-(L+t+t+t))) + ENNReal.ofReal (Real.exp (-(L+t+t+t))) ≤
      ENNReal.ofReal (Real.exp (-((1+1)*t))) * m * ENNReal.ofReal (2*Real.exp (-t)) := by
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl hm) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_add,← mul_assoc,mul_comm _ 2,mul_assoc,← Real.exp_add]
  rw [show -((1+1)*t) + -L + -t = -(L+t+t+t) by ring]
  linarith

end NonparametricBayes
