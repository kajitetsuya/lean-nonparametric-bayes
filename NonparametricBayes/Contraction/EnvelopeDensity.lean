/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.EnvelopeEvidence

/-! # A density version of the inverse-envelope evidence theorem
GV (2017), Problem 8.8 and (8.59), p. 230. State the ratio condition
by multiplication, so a candidate cannot silently have zero density
where the truth is positive. An extra nonnegative penalty is optional.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]

theorem absolutelyContinuous_and_ae_rnDeriv_le_of_density_le {m : X → ℝ≥0∞} (hm : Measurable m)
    (hp : P ≪ μ) (hq : Q ≪ μ)
    (h : ∀ᵐ x ∂μ, P.rnDeriv μ x ≤ Q.rnDeriv μ x * m x) :
    P ≪ Q ∧ ∀ᵐ x ∂P, P.rnDeriv Q x ≤ m x := by
  have he : P ≤ Q.withDensity m := by
    have hh := withDensity_mono (μ := μ) (f := P.rnDeriv μ) (g := Q.rnDeriv μ * m) h
    rwa [Measure.withDensity_rnDeriv_eq _ _ hp,
      withDensity_mul μ (Measure.measurable_rnDeriv _ _) hm,
      Measure.withDensity_rnDeriv_eq _ _ hq] at hh
  have ha := (Measure.absolutelyContinuous_of_le he).trans (withDensity_absolutelyContinuous Q m)
  refine ⟨ha,?_⟩
  filter_upwards [hp.ae_le h,hp.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) ha),
    ha.ae_le (Measure.rnDeriv_pos hq),hp.ae_le (Measure.rnDeriv_ne_top Q μ)] with x hx he' hn ht
  exact (ENNReal.mul_le_mul_iff_right hn.ne' ht).mp
    ((mul_comm _ _).le.trans (he'.le.trans hx))

/-- In particular the penalty can be the positive part of
log(√(P m)/h). The stronger bound with no penalty implies this
version even for envelopes without a finite mean. -/
theorem evidence_envelope_density_le {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hK : ∀ θ, K θ = sampleLaw (q θ) n) {ε : ℝ}
    {m : X → ℝ≥0∞} (hm : Measurable m) (hp : P ≪ μ) (hq : ∀ θ, q θ ≪ μ)
    (henv : ∀ θ, ∀ᵐ x ∂μ, P.rnDeriv μ x ≤ (q θ).rnDeriv μ x * m x)
    (penalty : Θ → ℝ≥0∞)
    (hh : ∀ θ, 18 * (1 + penalty θ + envelopeLevel P m (hellingerSq P (q θ))) *
      hellingerSq P (q θ) ≤ ENNReal.ofReal (ε^2)) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-(2*n*ε^2)))} ≤
      ENNReal.ofReal (Real.exp (-(n*ε^2))) := by
  have he θ := absolutelyContinuous_and_ae_rnDeriv_le_of_density_le hm hp (hq θ) (henv θ)
  have h (θ) (_ : θ ∈ (univ : Set Θ)) : 16 * (1 + envelopeLevel P m (hellingerSq P (q θ))) *
      hellingerSq P (q θ) ≤ ENNReal.ofReal (ε^2) := by
    refine le_trans (mul_le_mul' (mul_le_mul' (by norm_num : (16:ℝ≥0∞) ≤ 18)
      (add_le_add le_self_add le_rfl)) le_rfl) (hh θ)
  have h' := evidence_envelope_le (prior := π) (P := P) q MeasurableSet.univ (by simp)
    (fun θ _ => hK θ) (fun _ => m) (fun θ _ => (he θ).1) (fun θ _ => (he θ).2) h
  simpa only [measure_univ,mul_one] using h'

end NonparametricBayes
