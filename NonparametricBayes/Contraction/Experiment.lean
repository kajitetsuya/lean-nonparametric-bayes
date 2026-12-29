/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes
public import NonparametricBayes.Contraction.Risk
public import NonparametricBayes.Contraction.Likelihood

/-!
# A contraction inequality for general experiments

GV (2017), (8.7) and (8.19), pp. 197, 207. We select jointly measurable
Radon–Nikodym versions. The risk result holds for the update formed from the
absolutely continuous parts. A separate theorem verifies when this is a posterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [MeasurableSpace.CountableOrCountablyGenerated Θ X]

/-- A jointly measurable choice of likelihood ratios, indexed by data first. -/
def ratio (P : Measure X) (K : Kernel Θ X) (x : X) (θ : Θ) : ℝ≥0∞ :=
  K.rnDeriv (Kernel.const Θ P) θ x

theorem measurable_ratio (P : Measure X) (K : Kernel Θ X) :
    Measurable (Function.uncurry (ratio P K)) :=
  (K.measurable_rnDeriv (Kernel.const Θ P)).comp measurable_swap

variable {P : Measure X} [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K]
    {π : Measure Θ} [IsFiniteMeasure π]

theorem ratio_ae (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel Θ X) [IsMarkovKernel K] (θ : Θ) :
    (fun x => ratio P K x θ) =ᵐ[P] (K θ).rnDeriv P :=
  Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := Kernel.const Θ P) (a := θ)

/-- Common domination by the reference law is sufficient for the ratio update
to be a genuine disintegration. GV §1.3, pp. 6–7. -/
theorem isPosterior_ratio (F : Kernel X Θ) [IsMarkovKernel F]
    (hac : ∀ᵐ θ ∂π, K θ ≪ P) :
    IsPosterior π K (updateKernel π (ratio P K) (measurable_ratio P K) F) := by
  apply isPosterior_updateKernel (ν := P)
  filter_upwards [hac] with θ hθ
  rw [withDensity_congr_ae (ratio_ae P K θ), Measure.withDensity_rnDeriv_eq _ _ hθ]

theorem mean_ratio_le_one (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel Θ X) [IsMarkovKernel K] (θ : Θ) :
    (∫⁻ x, ratio P K x θ ∂P) ≤ 1 := by
  rw [lintegral_congr_ae (ratio_ae P K θ)]
  exact Measure.lintegral_rnDeriv_le.trans (prob_le_one)

/-- Finite priors yield finite evidence almost surely, without common domination. -/
theorem ae_lintegral_ratio_lt_top (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel Θ X) [IsMarkovKernel K] (π : Measure Θ) [IsFiniteMeasure π] :
    ∀ᵐ x ∂P, (∫⁻ θ, ratio P K x θ ∂π) < ∞ := by
  apply ae_lt_top (measurable_ratio P K).lintegral_prod_right
  rw [lintegral_lintegral_swap (measurable_ratio P K).aemeasurable]
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono fun θ => mean_ratio_le_one P K θ)
    (by simp [measure_lt_top]))

/-- Posterior risk from an order-k local witness, an arbitrary sieve S, and a
composite test. All bounds are in terms of the actual experiment laws. The two
parts of the witness mass are d for normalization and r for the failure bound.
The parameterization can be nonidentifiable. Compare GV Theorem 8.9 and Lemma 8.21. -/
theorem lintegral_measure_updateKernel_le_of_moments (F : Kernel X Θ) [IsMarkovKernel F]
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {d r v α β : ℝ≥0∞} (hd : d ≠ 0) (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hm : d + r ≤ π W) {u D k : ℝ} (hD : 0 < D) (hk : 0 < k)
    (h : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ),
      (kl P (K θ)).toReal ≤ u ∧ centeredLogMoment P (K θ) k hf ≤ v)
    (ht : Testable P K (A ∩ S) α β) :
    (∫⁻ x, updateKernel π (ratio P K) (measurable_ratio P K) F x A ∂P) ≤
      α + ((v / ENNReal.ofReal (D ^ k)) * π W) / r +
      (ENNReal.ofReal (Real.exp (-(u + D))) * d)⁻¹ * (β * π A + π Sᶜ) := by
  have hdom : ∀ θ ∈ A ∩ S, P.withDensity (fun x => ratio P K x θ) ≤ K θ := by
    intro θ _
    rw [withDensity_congr_ae (ratio_ae P K θ)]
    exact Measure.withDensity_rnDeriv_le _ _
  have hz : ENNReal.ofReal (Real.exp (-(u+D))) * d ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hd
  apply (risk_le_of_testable F (measurable_ratio P K) (ae_lintegral_ratio_lt_top P K π)
    hA hz hr hrt hm (fun θ _ => mean_ratio_le_one P K θ) hdom ht).trans
  refine add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right ?_ r)) le_rfl
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hW] with θ hθ
  obtain ⟨hf, hu, hv⟩ := h θ hθ
  apply le_trans _
      ((measure_setOf_lt_le_centeredLogMoment hf hu hD hk).trans (ENNReal.div_le_div_right hv _))
  apply measure_mono_ae
  filter_upwards [ratio_ae P K θ] with x hx using fun hx' => lt_of_eq_of_lt hx.symm hx'

end NonparametricBayes
