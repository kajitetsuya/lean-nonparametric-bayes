/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PriorMass

/-!
# Uniform quadratic neighborhoods with varying truths

A consequence of Kaji (2026), Theorem 2 and §3.2, for the centered neighborhoods
in GV (2017), (8.3), p. 197. Both laws and even the sample space may vary.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The probability-law diameter bound holds without mutual domination. -/
theorem hellingerSq_le_two (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : hellingerSq μ ν ≤ 2 := by
  let ρ := pairMeasure μ ν
  have hs (a b : ℝ≥0∞) :
      ENNReal.ofReal ((Real.sqrt a.toReal - Real.sqrt b.toReal) ^ 2) ≤ a + b := by
    calc
      _ ≤ ENNReal.ofReal (a.toReal + b.toReal) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [Real.sq_sqrt a.toReal_nonneg, Real.sq_sqrt b.toReal_nonneg,
          mul_nonneg (Real.sqrt_nonneg a.toReal) (Real.sqrt_nonneg b.toReal)]
      _ ≤ _ := by
        rw [ENNReal.ofReal_add a.toReal_nonneg b.toReal_nonneg]
        exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  calc
    _ ≤ ∫⁻ x, μ.rnDeriv ρ x + ν.rnDeriv ρ x ∂ρ := lintegral_mono fun x => hs _ _
    _ ≤ μ Set.univ + ν Set.univ := by
      rw [lintegral_add_left (Measure.measurable_rnDeriv μ ρ)]
      exact add_le_add Measure.lintegral_rnDeriv_le Measure.lintegral_rnDeriv_le
    _ = 2 := by simp [one_add_one_eq_two]

/-- Extended second-moment decomposition. No finiteness of variance is assumed. -/
theorem logMoment_two_eq (h : FiniteKL μ ν) :
    logMoment μ ν 2 = centeredLogMoment μ ν 2 h + (kl μ ν)^2 := by
  rw [centeredLogMoment_two_eq, logMoment_of_ac (absolutelyContinuous_finiteKL h)]
  simp only [Real.rpow_two, sq_abs]
  have hm := (measurable_llr μ ν).aestronglyMeasurable (μ := μ)
  have hn : 0 ≤ᵐ[μ] (fun x => llr μ ν x ^ 2) := .of_forall fun x => sq_nonneg _
  by_cases hl : MemLp (llr μ ν) 2 μ
  · have hi := (memLp_two_iff_integrable_sq hm).mp hl
    have he : (∫ x, llr μ ν x ^ 2 ∂μ) =
        variance (llr μ ν) μ + (kl μ ν).toReal ^ 2 := by
      rw [variance_eq_sub hl, kl_toReal_eq_integral_llr μ ν h, sub_add_cancel]
      rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, he,
      ENNReal.ofReal_add (variance_nonneg _ _) (sq_nonneg _), ofReal_variance hl,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]
  · rw [evariance_eq_top hm hl, top_add]
    by_contra he
    exact hl ((memLp_two_iff_integrable_sq hm).mpr
      ((lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) hn).mp he))

/-- The same finite coefficient controls KL and centered variation if and only if
one finite coefficient controls the squared upper log tail. The family may be empty.
The constants on the two sides need not coincide. -/
theorem jointQuadratic_iff {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (p q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (p i)]
    [∀ i, IsProbabilityMeasure (q i)] {c : ℝ} (hc : 1 < c) :
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, kl (p i) (q i) ≤ C * hellingerSq (p i) (q i) ∧
      ∃ h : FiniteKL (p i) (q i), centeredLogMoment (p i) (q i) 2 h ≤ C * hellingerSq (p i) (q i)) ↔
    (∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ i, tailLogMoment (p i) (q i) c 2 ≤ M * hellingerSq (p i) (q i)) := by
  constructor
  · rintro ⟨C, hC, H⟩
    refine ⟨C + (C * 2) * C, by finiteness, fun i => ?_⟩
    obtain ⟨hk, hf, hv⟩ := H i
    apply (tailLogMoment_le_logMoment hc 2).trans
    rw [logMoment_two_eq hf, sq, add_mul, mul_assoc (C * 2)]
    exact add_le_add hv (mul_le_mul' (hk.trans (mul_le_mul' le_rfl
      (hellingerSq_le_two _ _))) hk)
  · rintro ⟨M, hM, H⟩
    let a := ENNReal.ofReal (klUpperCoeff c) + ENNReal.ofReal (Real.log c)⁻¹ * M
    let b := ENNReal.ofReal (variationUpperCoeff c 2) + M
    have ha : a ≠ ∞ := by unfold a; finiteness
    have hb : b ≠ ∞ := by unfold b; finiteness
    refine ⟨max a b, by finiteness, fun i => ?_⟩
    have hk : kl (p i) (q i) ≤ a * hellingerSq (p i) (q i) := by
      unfold a
      rw [add_mul, mul_assoc]
      exact (kl_le_hellinger_add_tailLogMoment hc).trans
        (add_le_add le_rfl ((tailLogMoment_one_le_two _ _ hc).trans (mul_le_mul' le_rfl (H i))))
    have hf : FiniteKL (p i) (q i) :=
      lt_of_le_of_lt (hk.trans (mul_le_mul' le_rfl (hellingerSq_le_two _ _))) (by finiteness)
    refine ⟨hk.trans (mul_le_mul' (le_max_left _ _) le_rfl), hf,
      (centeredLogMoment_two_le hf).trans ?_⟩
    apply le_trans _ (mul_le_mul' (le_max_right a b) le_rfl)
    unfold b
    rw [add_mul]
    exact (logMoment_le_hellinger_add_tailLogMoment hc le_rfl).trans
      (add_le_add le_rfl (H i))

end NonparametricBayes
