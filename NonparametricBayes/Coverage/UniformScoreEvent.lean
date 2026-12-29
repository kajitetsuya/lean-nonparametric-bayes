/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreControl
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Uniform bounds along enough finite prefixes
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. Fatou controls the lower limit of a measurable majorant. One can then pass inequalities to the full score without measuring a supremum over parameters.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ} {F D : ℕ → ℝ → Ω → ℝ}

def smallPaths (F : ℕ → ℝ → Ω → ℝ) (A ε : ℝ) :=
  {z | ∃ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) A, |F j t z| < ε}

omit [IsProbabilityMeasure P] in
theorem majorant_failure_le {R : ℕ → Ω → ℝ≥0∞} {B : ℝ≥0∞}
    (hR : ∀ n, Measurable (R n)) (hb : ∀ n, (∫⁻ z, R n z ∂P) ≤ B)
    (hh : ∀ j t, t ∈ Icc (0:ℝ) A → ∀ z, ‖F j t z‖ₑ ≤ R j z)
    {ε : ℝ} (he : 0 < ε) :
    P (smallPaths F A ε)ᶜ ≤ B/ENNReal.ofReal ε := by
  have hm : Measurable (fun z => liminf (fun n => R n z) atTop) := Measurable.liminf hR
  have h := (lintegral_liminf_le (μ := P) (u := atTop) hR).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hi := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top
  refine le_trans (measure_mono ?_) (hi.trans ?_)
  · intro z hz
    by_contra hx
    apply hz
    have ht : liminf (fun n => R n z) atTop < ENNReal.ofReal ε := lt_of_not_ge hx
    refine (frequently_lt_of_liminf_lt (h := ht)).mono fun n hn t ht' => ?_
    have hu := (hh n t ht' z).trans_lt hn
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff he] at hu
    exact hu
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem uniform_score_event_le {u v : ℝ≥0∞}
    (hm : ∀ j, Measurable (F j 0)) (hd : ∀ j, Measurable (Function.uncurry (D j)))
    (h : ∀ j t, t ∈ Icc (0:ℝ) A → ∀ z, HasDerivAt (fun x => F j x z) (D j t z) t)
    (hc : ∀ j z, ContinuousOn (fun t => D j t z) (Icc (0:ℝ) A))
    (hu : ∀ j, (∫⁻ z, ‖F j 0 z‖ₑ ∂P) ≤ u)
    (hv : ∀ j t, t ∈ Icc (0:ℝ) A → (∫⁻ z, ‖D j t z‖ₑ ∂P) ≤ v)
    {ε : ℝ} (he : 0 < ε) :
    P (smallPaths F A ε)ᶜ ≤ (u + v*ENNReal.ofReal A)/ENNReal.ofReal ε :=
  majorant_failure_le (fun j => path_measurable (hm j) (hd j) A)
    (fun j => lintegral_pathCost_le_add_ofReal (hm j) (hd j) (hu j) (hv j))
    (fun j _ ht => eNorm_le_pathCost (h j) (hc j) ht) he

end NonparametricBayes.AdaptiveCredibleBall
