/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Stick
public import NonparametricBayes.Posterior.RandomMeasure

/-! # Countably many random atoms
For GV (2017), Lemma 3.4, p. 31 and Theorem 4.12, p. 72. Both weights
and locations may be random, with arbitrary dependence and repeated atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Countable I]

/-- A countable atomic measure with extended weights. -/
def atomicSeries (x : I → X) (w : I → ℝ≥0∞) : Measure X :=
  Measure.sum (fun i => w i • Measure.dirac (x i))

omit [Countable I] in
theorem atomicSeries_apply (x : I → X) (w : I → ℝ≥0∞) {s : Set X} (hs : MeasurableSet s) :
    atomicSeries x w s = ∑' i, w i * s.indicator 1 (x i) := by
  simp only [atomicSeries, Measure.sum_apply _ hs, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]

omit [Countable I] in
theorem atomicSeries_univ (x : I → X) (w : I → ℝ≥0∞) :
    atomicSeries x w univ = ∑' i, w i := by
  simp [atomicSeries_apply x w MeasurableSet.univ]

theorem measurable_atomicSeries {x : Ω → I → X} {w : Ω → I → ℝ≥0∞}
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => atomicSeries (x ω) (w ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [atomicSeries_apply _ _ hs]
  exact Measurable.tsum fun i => ((measurable_pi_apply i).comp hw).mul
    ((measurable_const.indicator hs).comp ((measurable_pi_apply i).comp hx))

/-- Turn weights into a probability-valued map, specifying a fallback only
when total mass fails to be one. -/
def seriesDraw (x : I → X) (w : I → ℝ≥0∞) (i : I) : ProbabilityMeasure X :=
  if h : (∑' j, w j) = 1 then
    ⟨atomicSeries x w, ⟨(atomicSeries_univ x w).trans h⟩⟩
  else ⟨Measure.dirac (x i), inferInstance⟩

omit [Countable I] in
theorem seriesDraw_coe (x : I → X) {w : I → ℝ≥0∞} (i : I) (h : (∑' j, w j) = 1) :
    (seriesDraw x w i : Measure X) = atomicSeries x w := by
  simp [seriesDraw,h]

theorem measurable_seriesDraw {x : Ω → I → X} {w : Ω → I → ℝ≥0∞}
    (hx : Measurable x) (hw : Measurable w) (i : I) :
    Measurable (fun ω => seriesDraw (x ω) (w ω) i) := by
  refine Measurable.subtype_mk (f := fun ω => (seriesDraw (x ω) (w ω) i : Measure X))
    (h := fun ω => (seriesDraw (x ω) (w ω) i).property) ?_
  have hm : Measurable (fun ω => ∑' j, w ω j) :=
    Measurable.tsum fun j => (measurable_pi_apply j).comp hw
  have he : (fun ω => (seriesDraw (x ω) (w ω) i : Measure X)) =
      fun ω => if (∑' j, w ω j) = 1 then atomicSeries (x ω) (w ω)
        else Measure.dirac (x ω i) := by
    funext ω
    by_cases h : (∑' j, w ω j) = 1 <;> simp [seriesDraw,h]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) (measurable_atomicSeries hx hw)
    (Measure.measurable_dirac.comp ((measurable_pi_apply i).comp hx))

/-- Stick weights in the codomain used by measures. -/
def stickMass (v : ℕ → ℝ) (n : ℕ) := ENNReal.ofReal (stickWeight v n)

theorem measurable_stickMass : Measurable stickMass := by
  apply Measurable.of_eval
  intro i
  unfold stickMass stickWeight stickRemainder
  fun_prop

theorem tsum_stickMass_eq_one {v : ℕ → ℝ} (hv : ∀ j, v j ∈ Icc 0 1)
    (hs : HasSum (stickWeight v) 1) :
    (∑' j, stickMass v j) = 1 := by
  unfold stickMass
  rw [← ENNReal.ofReal_tsum_of_nonneg (stickWeight_nonneg hv) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

theorem ae_seriesDraw_eq_atomicSeries {P : Measure Ω} [IsFiniteMeasure P]
    {V : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (V j)) (hv : ∀ j, ∀ᵐ ω ∂P, V j ω ∈ Icc 0 1)
    (he : Filter.Tendsto (fun n => ∫ ω, stickRemainder (fun j => V j ω) n ∂P)
      Filter.atTop (nhds 0)) (x : Ω → ℕ → X) :
    ∀ᵐ ω ∂P, (seriesDraw (x ω) (stickMass (fun j => V j ω)) 0 : Measure X) =
      atomicSeries (x ω) (stickMass (fun j => V j ω)) := by
  filter_upwards [ae_all_iff.mpr hv, (stick_exhaustion_iff hm hv).mpr he] with ω hw hs
  exact seriesDraw_coe _ _ (tsum_stickMass_eq_one hw hs)

end NonparametricBayes
