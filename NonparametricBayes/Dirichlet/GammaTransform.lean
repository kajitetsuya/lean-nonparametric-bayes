/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Dirichlet
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Transform identification and normalized gamma components
GV (2017), Appendix G, Propositions G.2–3, p. 563. Use the real transform
near the origin. The law-identification argument adapts Mathlib's complex
moment-generating function identity theorem to a local hypothesis.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- A nonzero common real transform on a neighborhood of zero identifies the law.
The nonzero premise prevents interpreting a divergent integral as zero. -/
theorem law_eq_of_mgf_near_zero {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hx : AEMeasurable X μ) (hy : AEMeasurable Y ν)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), mgf X μ t = mgf Y ν t ∧ mgf X μ t ≠ 0) :
    μ.map X = ν.map Y := by
  have h₁ : (0:ℝ) ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h] with t ht
    exact of_not_not fun he => ht.2 (mgf_undef he)
  have h₂ : (0:ℝ) ∈ interior (integrableExpSet Y ν) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h] with t ht
    exact of_not_not fun he => ht.2 (ht.1.trans (mgf_undef he))
  let S := interior (integrableExpSet X μ) ∩ interior (integrableExpSet Y ν)
  have hs : Convex ℝ S := convex_integrableExpSet.interior.inter convex_integrableExpSet.interior
  have hr : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF X μ t = complexMGF Y ν t := by
    apply Eventually.frequently
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, ht.1]
  have he : Set.EqOn (complexMGF X μ) (complexMGF Y ν) {z : ℂ | z.re ∈ S} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun z hz => hz.1)
      (analyticOnNhd_complexMGF.mono fun z hz => hz.2)
      (hs.linear_preimage Complex.reLm).isPreconnected (z₀ := ((0:ℝ) : ℂ)) ?_ ?_
    · exact ⟨h₁,h₂⟩
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨x,ht,hx'⟩ := hr
    refine ⟨fun n => x n, ?_, hx'⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    constructor
    · exact (Complex.continuous_ofReal.tendsto _).comp ht.1
    · simpa using ht.2
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hx, ← complexMGF_mul_I hy]
  exact he (by simp [S, h₁, h₂])

/-- Real transform of each unit-rate gamma component, including zero shape. -/
theorem mgf_gammaCell_eq (a : ℝ≥0) {t : ℝ} (ht : t < 1) :
    mgf id (gammaCell a) t = ((1-t) ^ (a:ℝ))⁻¹ := by
  by_cases ha : a = 0
  · simp [ha, gammaCell, mgf]
  have hp : 0 < (a:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
  have hpos : 0 < 1-t := sub_pos.mpr ht
  have hz := Real.rpow_pos_of_pos hpos (a:ℝ)
  have hi : (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂gammaCell a) =
      ENNReal.ofReal (((1-t) ^ (a:ℝ))⁻¹) := by
    rw [gammaCell, ite_eq_right ha, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (gammaPDF a 1) from (measurable_gammaPDFReal _ _).ennreal_ofReal)
      (by fun_prop)]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (((1-t) ^ (a:ℝ))⁻¹) * gammaPDF a (1-t) x ∂volume := by
        refine lintegral_congr fun x => ?_
        rw [Pi.mul_apply, gammaPDF, gammaPDF, ← ENNReal.ofReal_mul
          (gammaPDFReal_nonneg hp zero_lt_one x), ← ENNReal.ofReal_mul (inv_pos.mpr hz).le]
        congr 1
        unfold gammaPDFReal
        split
        · rw [Real.one_rpow, mul_assoc, ← Real.exp_add,
            show -(1*x) + t*x = -((1-t)*x) by ring]
          field_simp [hz.ne']
        · ring
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gammaPDF_eq_one hp hpos, mul_one]
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (Real.exp_pos _).le)
    (by fun_prop)]
  exact (congrArg ENNReal.toReal hi).trans (ENNReal.toReal_ofReal (inv_pos.mpr hz).le)

end NonparametricBayes
