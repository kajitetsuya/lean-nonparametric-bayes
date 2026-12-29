/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTransform
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Independence.Basic

/-! # A criterion for independence by invariance under exponential tilting
Used for the gamma representation in GV (2017), Proposition G.2, p. 563.
The criterion itself does not refer to gamma variables.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

/-- If all sufficiently small tilts by a real variable Y preserve the marginal
law of X, then X and Y are independent. -/
theorem indepFun_indep_of_tilt_invariant {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < mgf Y μ t ∧
      (μ.tilted (fun x => t * Y x)).map X = μ.map X) : IndepFun X Y μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s b hs hb
  let A := X ⁻¹' s
  have hA : MeasurableSet A := hx hs
  by_cases hz : μ A = 0
  · change μ (A ∩ Y ⁻¹' b) = μ A * _
    rw [hz, zero_mul]
    exact measure_mono_null inter_subset_left hz
  have hfin : IsFiniteMeasure (μ A • μ) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top _ _⟩
  have he : (μ.restrict A).map Y = (μ A • μ).map Y := by
    apply law_eq_of_mgf_near_zero hy.aemeasurable hy.aemeasurable
    filter_upwards [ht] with t h
    have hprob := congrArg (fun m : Measure E => m s) h.2
    change (μ.tilted (fun x => t * Y x)).map X s = μ.map X s at hprob
    rw [Measure.map_apply hx hs, Measure.map_apply hx hs, tilted_mul_apply_eq_ofReal_integral_mgf'
      (X := Y) (t := t) hA, integral_div] at hprob
    change ENNReal.ofReal (mgf Y (μ.restrict A) t / mgf Y μ t) = μ A at hprob
    have hnn : 0 ≤ mgf Y (μ.restrict A) t :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hreal := congrArg ENNReal.toReal hprob
    rw [ENNReal.toReal_ofReal (div_nonneg hnn h.1.le)] at hreal
    have he' : mgf Y (μ.restrict A) t = (μ A).toReal * mgf Y μ t :=
      (div_eq_iff h.1.ne').mp hreal
    rw [he']
    constructor
    · unfold mgf
      rw [integral_smul_measure, smul_eq_mul]
    · exact mul_ne_zero (ENNReal.toReal_pos hz (measure_ne_top _ _)).ne' h.1.ne'
  have ee := congrArg (fun m : Measure ℝ => m b) he
  change (μ.restrict A).map Y b = (μ A • μ).map Y b at ee
  rw [Measure.map_apply hy hb, Measure.map_apply hy hb, Measure.restrict_apply (hy hb),
    smul_apply, smul_eq_mul, inter_comm] at ee
  exact ee

end NonparametricBayes
