/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Hellinger.UniformVariation
public import NonparametricBayes.Hellinger.UniformKL
public import NonparametricBayes.Hellinger.Centering
public import Mathlib.Probability.Moments.Variance

/-!
# A single tail condition for the two prior-mass discrepancies

Kaji (2026), Theorem 2, combined with GV (2017), (8.3), p. 197.
The cutoff is arbitrary. No common reference measure or bounded likelihood ratio
is required. The variance estimate has no loss from centering.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- On a strict likelihood-ratio tail the first log moment follows from the second.
The inequality includes failure of absolute continuity. -/
theorem tailLogMoment_one_le_two (μ ν : Measure X) {c : ℝ} (hc : 1 < c) :
    tailLogMoment μ ν c 1 ≤ ENNReal.ofReal (Real.log c)⁻¹ * tailLogMoment μ ν c 2 := by
  have hp := Real.log_pos hc
  by_cases h : μ ≪ ν
  · rw [tailLogMoment_of_ac h, tailLogMoment_of_ac h,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_tailEvent μ ν c)] with x hx
    change Real.log c < llr μ ν x at hx
    rw [Real.rpow_one, Real.rpow_two, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_inv_mul, le_div_iff₀ hp, sq]
    exact mul_le_mul_of_nonneg_left hx.le (hp.trans hx).le
  rw [tailLogMoment_of_not_ac h, tailLogMoment_of_not_ac h,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne']

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Centering at finite KL gives the extended variance, including infinite variance. -/
theorem centeredLogMoment_two_eq (h : FiniteKL μ ν) :
    centeredLogMoment μ ν 2 h = evariance (llr μ ν) μ := by
  simp only [centeredLogMoment, Real.rpow_two, sq_abs, kl_toReal_eq_integral_llr μ ν h,
    evariance_eq_lintegral_ofReal]

/-- The order-two variation does not increase under centering. -/
theorem centeredLogMoment_two_le (h : FiniteKL μ ν) :
    centeredLogMoment μ ν 2 h ≤ logMoment μ ν 2 := by
  rw [centeredLogMoment_two_eq, logMoment_of_ac (absolutelyContinuous_finiteKL h)]
  simp only [Real.rpow_two, sq_abs]
  have hm := (measurable_llr μ ν).aestronglyMeasurable (μ := μ)
  by_cases htop : (∫⁻ x, ENNReal.ofReal (llr μ ν x ^ 2) ∂μ) = ∞
  · exact htop.symm ▸ le_top
  have hn : 0 ≤ᵐ[μ] (fun x => llr μ ν x ^ 2) := .of_forall fun x => sq_nonneg _
  have hi : Integrable (fun x => llr μ ν x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) hn).mp htop
  rw [← ofReal_variance ((memLp_two_iff_integrable_sq hm).mpr hi),
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal (variance_le_expectation_sq hm)

/-- Two separate budgets generalize the common squared radius in GV (8.3), p. 197. -/
def InKLRegion (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u v : ℝ≥0∞) : Prop :=
  kl μ ν < u ∧ ∃ h : FiniteKL μ ν, centeredLogMoment μ ν 2 h < v

/-- A Hellinger and truncated-moment witness implies both budget conditions.
The budgets may differ, and the tail allowance need not be quadratic in distance. -/
theorem inKLRegion_of_tail {c : ℝ} (hc : 1 < c) {r t u v : ℝ≥0∞}
    (hh : hellingerSq μ ν ≤ r) (ht : tailLogMoment μ ν c 2 ≤ t)
    (hu : ENNReal.ofReal (klUpperCoeff c) * r + ENNReal.ofReal (Real.log c)⁻¹ * t < u)
    (hv : ENNReal.ofReal (variationUpperCoeff c 2) * r + t < v) :
    InKLRegion μ ν u v := by
  have hk := (kl_le_hellinger_add_tailLogMoment (μ := μ) (ν := ν) hc).trans
    (add_le_add (mul_le_mul' le_rfl hh)
      ((tailLogMoment_one_le_two μ ν hc).trans (mul_le_mul' le_rfl ht)))
  have hku := lt_of_le_of_lt hk hu
  have hf : FiniteKL μ ν := lt_of_lt_of_le hku le_top
  refine ⟨hku, hf, lt_of_le_of_lt ((centeredLogMoment_two_le hf).trans ?_) hv⟩
  exact (logMoment_le_hellinger_add_tailLogMoment hc le_rfl).trans
    (add_le_add (mul_le_mul' le_rfl hh) ht)

/-- Outer mass comparison for arbitrary sets. For an evidence proof retain a measurable
witness as in the following result, since a lower bound on outer mass alone is insufficient. -/
theorem le_priorMass_klRegion {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ)
    (p : Θ → Measure X) [∀ θ, IsProbabilityMeasure (p θ)]
    {W : Set Θ} {c : ℝ} (hc : 1 < c) {r t u v m : ℝ≥0∞} (hm : m ≤ π W)
    (hh : ∀ θ ∈ W, hellingerSq μ (p θ) ≤ r)
    (ht : ∀ θ ∈ W, tailLogMoment μ (p θ) c 2 ≤ t)
    (hu : ENNReal.ofReal (klUpperCoeff c) * r + ENNReal.ofReal (Real.log c)⁻¹ * t < u)
    (hv : ENNReal.ofReal (variationUpperCoeff c 2) * r + t < v) :
    m ≤ π {θ | InKLRegion μ (p θ) u v} :=
  hm.trans (measure_mono fun θ hθ => inKLRegion_of_tail hc (hh θ hθ) (ht θ hθ) hu hv)

/-- A measurable witness for inner prior mass in a KL region, in the sense of GV
Definition 6.15, p. 138, refined by a centered second moment. The tail bound
is needed only on the witness. No measurability of the parameterization is needed. -/
theorem exists_klWitness {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ)
    (p : Θ → Measure X) [∀ θ, IsProbabilityMeasure (p θ)]
    {W : Set Θ} (hW : MeasurableSet W) {c : ℝ} (hc : 1 < c)
    {r M u v m : ℝ≥0∞} (hm : m ≤ π W)
    (hh : ∀ θ ∈ W, hellingerSq μ (p θ) ≤ r)
    (ht : ∀ θ ∈ W, tailLogMoment μ (p θ) c 2 ≤ M * hellingerSq μ (p θ))
    (hu : (ENNReal.ofReal (klUpperCoeff c) + ENNReal.ofReal (Real.log c)⁻¹ * M) * r < u)
    (hv : (ENNReal.ofReal (variationUpperCoeff c 2) + M) * r < v) :
    ∃ B : Set Θ, MeasurableSet B ∧ m ≤ π B ∧ ∀ θ ∈ B, InKLRegion μ (p θ) u v := by
  rw [add_mul, mul_assoc] at hu
  rw [add_mul] at hv
  exact ⟨W, hW, hm, fun θ hθ => inKLRegion_of_tail hc (hh θ hθ)
    ((ht θ hθ).trans (mul_le_mul' le_rfl (hh θ hθ))) hu hv⟩

end NonparametricBayes
