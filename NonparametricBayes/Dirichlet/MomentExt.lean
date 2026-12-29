/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTransform
public import Mathlib.Probability.Moments.MGFAnalytic

/-! # Law identification from ordinary moments
An analytic tool for the beta marginals in GV (2017), Appendix G, p. 563.
The exponential moment hypothesis is local to zero.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Λ → ℝ}

theorem law_eq_of_moments (hx : AEMeasurable X P) (hy : AEMeasurable Y Q)
    (hP : 0 ∈ interior (integrableExpSet X P)) (hQ : 0 ∈ interior (integrableExpSet Y Q))
    (h : ∀ n : ℕ, (∫ ω, X ω ^ n ∂P) = ∫ ω, Y ω ^ n ∂Q) :
    P.map X = Q.map Y := by
  have hp := hasFPowerSeriesAt_mgf hP
  have hq := hasFPowerSeriesAt_mgf hQ
  simp only [zero_mul, Real.exp_zero, mul_one, h] at hp hq
  have hs := hp.sub hq
  rw [sub_self] at hs
  apply law_eq_of_mgf_near_zero hx hy
  filter_upwards [hs.eventually_eq_zero, mem_interior_iff_mem_nhds.mp hP] with t ht hi
  exact ⟨sub_eq_zero.mp ht, (mgf_pos hi).ne'⟩

theorem zero_mem_interior_integrableExpSet (hx : Measurable X)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Icc 0 1) : 0 ∈ interior (integrableExpSet X P) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.Eventually.of_forall
  intro t
  apply Integrable.mono' (integrable_const (Real.exp |t|))
    (measurable_const.mul hx).exp.aestronglyMeasurable
  filter_upwards [hX] with ω hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self t) hw.1).trans
    (mul_le_of_le_one_right (abs_nonneg t) hw.2))

/-- A convenient form using only nonnegative integrals on the unit interval. -/
theorem law_eq_of_unit_moments (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Icc 0 1) (hY : ∀ᵐ ω ∂Q, Y ω ∈ Icc 0 1)
    (h : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω) ^ n ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Y ω) ^ n ∂Q) :
    P.map X = Q.map Y := by
  apply law_eq_of_moments hx.aemeasurable hy.aemeasurable
    (zero_mem_interior_integrableExpSet hx hX) (zero_mem_interior_integrableExpSet hy hY)
  intro n
  rw [integral_eq_lintegral_of_nonneg_ae (hX.mono fun _ hw => pow_nonneg hw.1 n)
      (hx.pow_const n).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hY.mono fun _ hw => pow_nonneg hw.1 n)
      (hy.pow_const n).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  refine (lintegral_congr_ae ?_).trans ((h n).trans (lintegral_congr_ae ?_))
  · filter_upwards [hX] with ω hw using ENNReal.ofReal_pow hw.1 _
  · filter_upwards [hY] with ω hw using (ENNReal.ofReal_pow hw.1 _).symm

end NonparametricBayes
