/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Tactic.Linarith

/-! # Point masses and concentration of probability laws
GV (2017), Proposition 6.2, p. 124. The index filter need not admit
a countable basis. Neighborhoods need not be measurable.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace NonparametricBayes

variable {Θ I : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ] [OpensMeasurableSpace Θ]

theorem dirac_test_estimate (μ : Measure Θ) [IsProbabilityMeasure μ]
    (f : Θ →ᵇ ℝ) (θ : Θ) {ε : ℝ} (he : 0 < ε) :
    dist (∫ x, f x ∂μ) (f θ) ≤
      ε + 2 * ‖f‖ * μ.real {x | dist (f x) (f θ) < ε}ᶜ := by
  let U := {x | dist (f x) (f θ) < ε}
  have hu : MeasurableSet U := measurableSet_lt
    (f.continuous.measurable.dist measurable_const) measurable_const
  have hi : Integrable (fun x => f x) μ :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  have hj := (integrable_const (μ := μ) (2 * ‖f‖)).indicator hu.compl
  have hh : (∫ x, ‖f x - f θ‖ ∂μ) ≤
      ∫ x, ε + Uᶜ.indicator (fun _ => 2 * ‖f‖) x ∂μ := by
    refine integral_mono (hi.sub (integrable_const _)).norm ((integrable_const _).add hj) ?_
    intro x
    by_cases hx : x ∈ U
    · simp only [indicator_of_notMem (notMem_compl_iff.mpr hx),add_zero]
      rw [← dist_eq_norm]
      exact le_of_lt hx
    simp only [indicator_of_mem (mem_compl hx)]
    linarith [norm_sub_le (f x) (f θ),f.norm_coe_le_norm x,f.norm_coe_le_norm θ]
  rw [integral_add (integrable_const ε) hj,integral_indicator hu.compl,
    setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_comm (μ.real _)] at hh
  have h : (∫ x, f x - f θ ∂μ) = (∫ x, f x ∂μ) - f θ := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [dist_eq_norm,← h]
  exact (norm_integral_le_integral_norm _).trans hh

theorem dirac_limit_of_concentration {L : Filter I} {ν : I → ProbabilityMeasure Θ} {θ : Θ}
    (h : ∀ U ∈ 𝓝 θ, Tendsto (fun i => (ν i : Measure Θ) Uᶜ) L (𝓝 0)) :
    Tendsto ν L (𝓝 (diracProba θ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto _ L (𝓝 (∫ x, f x ∂Measure.dirac θ))
  rw [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let U := {x | dist (f x) (f θ) < ε/2}
  have hu : U ∈ 𝓝 θ := f.continuous.continuousAt (Metric.ball_mem_nhds _ (half_pos he))
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h U hu)
  have hh : Tendsto (fun i => ε/2 + 2 * ‖f‖ * (ν i : Measure Θ).real Uᶜ) L (𝓝 (ε/2)) := by
    simpa [Function.comp_def,measureReal_def] using
      (ht.const_mul (2 * ‖f‖)).const_add (ε/2)
  filter_upwards [hh.eventually (gt_mem_nhds (half_lt_self he))] with i hi
  exact (dirac_test_estimate (ν i) f θ (half_pos he)).trans_lt hi

theorem dirac_limit_iff [HasOuterApproxClosed Θ] {L : Filter I}
    {ν : I → ProbabilityMeasure Θ} {θ : Θ} :
    Tendsto ν L (𝓝 (diracProba θ)) ↔
      ∀ U ∈ 𝓝 θ, Tendsto (fun i => (ν i : Measure Θ) Uᶜ) L (𝓝 0) := by
  refine ⟨fun h U hU => ?_,dirac_limit_of_concentration⟩
  obtain ⟨V,hv,ho,hθ⟩ := mem_nhds_iff.mp hU
  have he : (diracProba θ : Measure Θ) Vᶜ = 0 := by
    change Measure.dirac θ Vᶜ = 0
    rw [Measure.dirac_apply' θ ho.measurableSet.compl]
    exact indicator_of_notMem (notMem_compl_iff.mpr hθ) _
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h ho.isClosed_compl
  rw [he] at hl
  have ht : Tendsto (fun i => (ν i : Measure Θ) Vᶜ) L (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) (.of_forall fun _ => measure_mono (compl_subset_compl.mpr hv))

end NonparametricBayes
