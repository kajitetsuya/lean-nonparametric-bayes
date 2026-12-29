/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaFixed

/-! # Identification by a random one-point update
GV (2017), Lemma 4.13, p. 73. The normalized-gamma form of the
equation is used throughout. The conclusion does not depend on first
constructing a law on the full space of probability measures.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} [IsProbabilityMeasure η]

/-- A strictly contractive multiplier almost surely has a strictly
contractive mean. No uniform gap is required. -/
theorem integrable_and_integral_norm_lt_one {c : Ω → ℝ} (hc : Measurable c)
    (hl : ∀ᵐ ω ∂η, ‖c ω‖ < 1) :
    Integrable c η ∧ (∫ ω, ‖c ω‖ ∂η) < 1 := by
  have hb : ∀ᵐ ω ∂η, ‖c ω‖ ≤ 1 := hl.mono fun _ h => h.le
  have hi := Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable hb
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ᵐ[η] (fun ω => 1 - ‖c ω‖) := hb.mono fun _ h => sub_nonneg.mpr h
  have hp : 0 < ∫ ω, 1 - ‖c ω‖ ∂η := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi.norm)).mp he.symm
    obtain ⟨ω,hω,heq⟩ := (hl.and hz).exists
    exact (sub_pos.mpr hω).ne' heq
  rw [integral_sub (integrable_const _) hi.norm] at hp
  simpa using hp

variable {X : Type*} [MeasurableSpace X] {H : Measure X} [IsProbabilityMeasure H]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure H] in
/-- The old weight contracts strictly, even with a very small positive
new shape. -/
theorem gammaInnovation_contraction {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b) :
    ∀ᵐ z ∂gammaInnovation H m b, ‖z.1 / (z.1 + z.2.1)‖ < 1 := by
  filter_upwards [gammaInnovation_pos (H := H) hm hb] with z hz
  have hp := add_pos hz.1 hz.2
  rw [Real.norm_of_nonneg (div_nonneg hz.1.le hp.le), div_lt_one hp]
  exact lt_add_of_pos_right _ hz.2

/-- Uniqueness of the law for arbitrary positive old and new gamma shapes. -/
theorem gamma_fixed_unique {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b)
    (hD : reinforceKernel D m b ∘ₘ H = D) (hQ : reinforceKernel Q m b ∘ₘ H = Q) : D = Q := by
  have hc : Measurable (fun z : ℝ × ℝ × X => z.1 / (z.1 + z.2.1)) := by fun_prop
  obtain ⟨hi,hr⟩ :=
      integrable_and_integral_norm_lt_one hc (gammaInnovation_contraction (H := H) hm hb)
  exact (isAtomicFixed_of_gamma hm hb hD).unique (isAtomicFixed_of_gamma hm hb hQ)
    hc (by fun_prop) (by fun_prop) hi hr

/-- Given an initial Dirichlet process, the unit shape recursion
determines it among *all* probability laws on countably additive probabilities. -/
theorem IsDirichletProcess.unique_stationary_eq {α : Measure X} [IsFiniteMeasure α]
    (hD : IsDirichletProcess α D)
    (hQ : reinforceKernel Q (α univ).toNNReal 1 ∘ₘ ((α univ)⁻¹ • α) = Q) : D = Q := by
  have hp : IsProbabilityMeasure ((α univ)⁻¹ • α) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hD.1 (measure_ne_top _ _)]⟩
  exact gamma_fixed_unique (ENNReal.toNNReal_pos hD.1 (measure_ne_top _ _))
    zero_lt_one hD.stationary_eq hQ

end NonparametricBayes
