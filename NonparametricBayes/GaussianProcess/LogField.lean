/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianRisk
public import NonparametricBayes.Series.ExponentialKernel
public import NonparametricBayes.Consistency.Countable

/-! # A log-density field in an arbitrary Banach parameter space
GV (2017), Theorem 11.21, pp. 321–322. Work with any
probability reference. Additive parameter-specific shifts
are invisible to the forward statistical geometry.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {F : E → X → ℝ}

/-- A jointly measurable field of log densities. Each is essentially bounded, and differences are
bounded by the parameter distance up to a constant shift. -/
def LogField (ν : Measure X) (F : E → X → ℝ) :=
  Measurable (Function.uncurry F) ∧
  (∀ w, ∃ M : ℝ, ∀ᵐ x ∂ν, |F w x| ≤ M) ∧
  ∀ w y, ∃ c : ℝ, ∀ᵐ x ∂ν, |(F w x - F y x) - c| ≤ dist w y

theorem logField_of_dual (ν : Measure X) (L : X → StrongDual ℝ E)
    (hl : ∀ x, ‖L x‖ ≤ 1) (hm : ∀ w, Measurable (fun x => L x w)) :
    LogField ν (fun w x => L x w) := by
  have he (y : E) (x) : |L x y| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((L x).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (hl x))
  refine ⟨measurable_uncurry_of_continuous_of_measurable (fun x => (L x).continuous) hm,
    fun w => ⟨‖w‖,ae_of_all _ (he w)⟩,fun w y => ⟨0,ae_of_all _ fun x => ?_⟩⟩
  rw [sub_zero,← map_sub,dist_eq_norm]
  exact he _ _

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem LogField.isProbabilityMeasure_exponentialLaw (h : LogField ν F) (w : E) :
    IsProbabilityMeasure (exponentialLaw ν (F w)) := by
  obtain ⟨M,hM⟩ := h.2.1 w
  exact (logPartition_bound (f := F w) (h.1.comp measurable_prodMk_left) hM).1

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem LogField.isMarkovKernel_exponentialKernel (h : LogField ν F) :
    IsMarkovKernel (exponentialKernel ν h.1) :=
  NonparametricBayes.isMarkovKernel_exponentialKernel h.1 h.2.1

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem LogField.geometry (h : LogField ν F) (w y : E)
    [IsProbabilityMeasure (exponentialLaw ν (F w))]
    [IsProbabilityMeasure (exponentialLaw ν (F y))] :
    (hellingerSq (exponentialLaw ν (F w)) (exponentialLaw ν (F y))).toReal ≤ dist w y ^ 2/2 ∧
    kl (exponentialLaw ν (F w)) (exponentialLaw ν (F y)) ≤ ENNReal.ofReal (dist w y ^ 2/2) ∧
    logMoment (exponentialLaw ν (F w)) (exponentialLaw ν (F y)) 2 ≤
      ENNReal.ofReal ((2*dist w y)^2) := by
  obtain ⟨c,hc⟩ := h.2.2 w y
  have hm (z) : Measurable (F z) := h.1.comp measurable_prodMk_left
  obtain ⟨ha,hb,_,ht⟩ := exponential_link (μ := ν) (P := exponentialLaw ν (F w))
    (Q := exponentialLaw ν (F y)) (hm w) (hm y) (a := logPartition ν (F w))
    (b := logPartition ν (F y)) rfl rfl dist_nonneg hc
  refine ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
    (ENNReal.toReal_ofReal (by positivity)),hb,?_⟩
  simpa only [rpow_two] using ht 2 zero_lt_two

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem LogField.inKLRegion_exponentialLaw (h : LogField ν F) (w : E) {r : ℝ} (hr : 0 < r)
    [∀ z, IsProbabilityMeasure (exponentialLaw ν (F z))] :
    ∀ y ∈ ball w (2*r), InKLRegion (exponentialLaw ν (F w)) (exponentialLaw ν (F y))
      (ENNReal.ofReal (25*r^2)) (ENNReal.ofReal (25*r^2)) := by
  intro y hy
  have hd : dist w y < 2*r := by rw [dist_comm]; exact mem_ball.mp hy
  have hs := pow_lt_pow_left₀ hd dist_nonneg (by decide : 2 ≠ 0)
  obtain ⟨_,hk,ht⟩ := h.geometry w y
  have hf := hk.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hk.trans_lt ?_,hf,((centeredLogMoment_two_le hf).trans ht).trans_lt ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)

end NonparametricBayes
