/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Disintegration

/-!
# Predictive domination and testing

A version-free special case of the testing method in GV (2017), pp. 138–139.
The required lower bound is a comparison of measures, not a KL small ball.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {π : Measure Θ} {K : Kernel Θ X} {P : Measure X}

/-- A whole observational equivalence class may provide the witness. Neither a
point prior nor a measurable singleton is required. -/
theorem predictive_dominates_le_of_fiber {W : Set Θ} (hW : MeasurableSet W)
    (hf : ∀ θ ∈ W, K θ = P) : π W • P ≤ K ∘ₘ π := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [smul_apply, smul_eq_mul, mul_comm, ← setLIntegral_const,
    Measure.bind_apply hs K.aemeasurable]
  apply le_trans _ (setLIntegral_le_lintegral W _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  exact (congrArg (fun m : Measure X => m s) (hf θ hθ)).symm.le

variable [IsFiniteMeasure π] [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

/-- Under a predictive lower bound, posterior risk is controlled by the weighted
testing error, with no exceptional set or regularity conditions on either space. -/
theorem IsPosterior.risk_le_of_domination (hR : IsPosterior π K R)
    {m α β : ℝ≥0∞} (hm : m ≠ 0) (hf : m ≠ ∞) (hd : m • P ≤ K ∘ₘ π)
    {A : Set Θ} (ha : MeasurableSet A) (ht : Testable P K A α β) :
    (∫⁻ x, R x A ∂P) ≤ α + m⁻¹ * (β * π A) := by
  obtain ⟨a, hmeas, hle, hsize, hmiss⟩ := ht
  have hz : P.withDensity (fun _ => m) ≤ K ∘ₘ π := by rwa [withDensity_const]
  have hb : Measurable (fun x => 1 - a x) := measurable_const.sub hmeas
  have hh := hR.risk_le ha measurable_const hz hmeas hb
    (fun x => (add_tsub_cancel_of_le (hle x)).ge) hm hf
  simp only [lt_self_iff_false, Set.ofPred_false, measure_empty, add_zero] at hh
  apply hh.trans
  refine add_le_add hsize (mul_le_mul' le_rfl ?_)
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem ha] with θ hθ using hmiss θ hθ

/-- Full rejection under perfect separation and a positive mass fiber.
This includes noiseless experiments with overlapping parameter labels. -/
theorem IsPosterior.ae_zero_eq_zero_of_separated (hR : IsPosterior π K R)
    {W A : Set Θ} (hW : MeasurableSet W) (hm : π W ≠ 0) (h : ∀ θ ∈ W, K θ = P)
    (ha : MeasurableSet A) (ht : Testable P K A 0 0) : ∀ᵐ x ∂P, R x A = 0 := by
  have hr := hR.risk_le_of_domination hm (measure_ne_top π W)
    (predictive_dominates_le_of_fiber hW h) ha ht
  apply (lintegral_eq_zero_iff (R.measurable_coe ha)).mp
  exact le_antisymm (by simpa using hr) bot_le

end NonparametricBayes
