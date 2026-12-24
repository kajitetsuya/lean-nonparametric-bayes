/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Posterior

/-!
# Lower bounds on evidence via the mass of failed witnesses

An alternative to the Jensen arguments in GV (2017), Lemma 8.10 (p. 200)
and Lemma 8.21 (p. 208). Bound the prior mass of parameters giving insufficient
weight, then apply Markov and Tonelli. Works without log integrability.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Deterministic split. If evidence is small, at least the reserved amount of
witness mass must have fallen below the pointwise threshold. -/
theorem reserve_le_failed_mass {π : Measure Θ} {W : Set Θ}
    {c d r : ℝ≥0∞} (hm : d + r ≤ π W)
    {w : Θ → ℝ≥0∞} (hw : Measurable w)
    (hl : (∫⁻ θ, w θ ∂π) < c * d) :
    r ≤ π.restrict W {θ | w θ < c} := by
  have hg : π.restrict W {θ | c ≤ w θ} < d := by
    by_contra! he
    exact (not_lt_of_ge ((mul_le_mul' le_rfl he).trans
      ((mul_meas_ge_le_lintegral hw c).trans (setLIntegral_le_lintegral W w)))) hl
  have hu : {θ | c ≤ w θ} ∪ {θ | w θ < c} = univ := by
    ext θ
    exact iff_of_true (le_or_gt c (w θ)) (mem_univ θ)
  have hh := measure_union_le (μ := π.restrict W) {θ | c ≤ w θ} {θ | w θ < c}
  rw [hu, Measure.restrict_apply_univ] at hh
  by_contra! he
  exact (not_lt_of_ge (hm.trans hh)) (ENNReal.add_lt_add hg he)

/-- A lower-tail inequality with an integrated error and arbitrary witness
reserve. The prior and data measure are merely s-finite. -/
theorem evidence_failure_mul_le {π : Measure Θ} [SFinite π] (P : Measure X) [SFinite P]
    {W : Set Θ} {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {d r : ℝ≥0∞} (hm : d + r ≤ π W) (c : ℝ≥0∞) :
    r * P {x | (∫⁻ θ, w x θ ∂π) < c * d} ≤
      ∫⁻ θ in W, P {x | w x θ < c} ∂π := by
  let f : X → Θ → ℝ≥0∞ := fun x => {θ | w x θ < c}.indicator 1
  have hf : Measurable (Function.uncurry f) := by
    have hs := measurableSet_lt hw (measurable_const (a := c))
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hs
  have hg : Measurable (fun x => ∫⁻ θ in W, f x θ ∂π) := hf.lintegral_prod_right
  calc
    _ ≤ r * P {x | r ≤ ∫⁻ θ in W, f x θ ∂π} := by
      apply mul_le_mul' le_rfl
      refine measure_mono fun x hx => ?_
      have hxw : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
      change r ≤ ∫⁻ θ in W, f x θ ∂π
      rw [show f x = {θ | w x θ < c}.indicator (1 : Θ → ℝ≥0∞) from rfl,
        lintegral_indicator_one (measurableSet_lt hxw measurable_const)]
      exact reserve_le_failed_mass hm hxw hx
    _ ≤ ∫⁻ x, ∫⁻ θ in W, f x θ ∂π ∂P := mul_meas_ge_le_lintegral hg r
    _ = _ := by
      rw [lintegral_lintegral_swap hf.aemeasurable]
      refine lintegral_congr fun θ => ?_
      have ht : Measurable (fun x => w x θ) := hw.comp (measurable_id.prodMk measurable_const)
      exact lintegral_indicator_one (measurableSet_lt ht measurable_const)

end NonparametricBayes
