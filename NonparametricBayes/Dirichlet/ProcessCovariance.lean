/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessMoments
public import Mathlib.Probability.Moments.Covariance

/-! # Covariance of Dirichlet process evaluations
GV (2017), Proposition 4.2, p. 60. The covariance here is Mathlib's
centered real covariance, for any two measurable sets.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

theorem memLp_eval_real (D : Measure (ProbabilityMeasure X)) [IsFiniteMeasure D]
    {s : Set X} (hs : MeasurableSet s) (q : ℝ≥0∞) :
    MemLp (fun p : ProbabilityMeasure X => (p : Measure X).real s) q D := by
  have hm : Measurable (fun p : ProbabilityMeasure X => (p : Measure X).real s) :=
    ((Measure.measurable_coe hs).comp measurable_subtypeVal).ennreal_toReal
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
  change ‖(p : Measure X).real s‖ ≤ 1
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem IsDirichletProcess.mean_real_eq (h : IsDirichletProcess α D)
    {s : Set X} (hs : MeasurableSet s) :
    (∫ p, (p : Measure X).real s ∂D) = α.real s / α.real univ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => measureReal_nonneg)
    (memLp_eval_real D hs 2).aestronglyMeasurable]
  simp only [ofReal_measureReal (measure_ne_top _ _), h.mean_eq hs, ENNReal.toReal_div]
  rfl

theorem IsDirichletProcess.covariance_measureReal_eq (h : IsDirichletProcess α D)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    covariance (fun p : ProbabilityMeasure X => (p : Measure X).real s)
        (fun p => (p : Measure X).real t) D =
      (α.real (s ∩ t) / α.real univ -
        (α.real s / α.real univ) * (α.real t / α.real univ)) / (α.real univ + 1) := by
  have hs' := memLp_eval_real D hs 2
  have ht' := memLp_eval_real D ht 2
  have he := congrArg ENNReal.toReal (h.cross_mul_eq hs ht)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (by simp),
    ENNReal.toReal_one, ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
    ENNReal.toReal_mul] at he
  have hpos : 0 < (α univ).toReal := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  rw [covariance_eq_sub hs' ht', h.mean_real_eq hs, h.mean_real_eq ht]
  simp only [Pi.mul_apply]
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (hs'.aestronglyMeasurable.mul ht'.aestronglyMeasurable)]
  simp only [ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal (measure_ne_top _ _)]
  unfold Measure.real
  rw [← eq_div_iff (by positivity : (α univ).toReal + 1 ≠ 0)] at he
  rw [← eq_div_iff hpos.ne'] at he
  rw [he]
  field_simp
  ring

end NonparametricBayes
