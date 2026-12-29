/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.StarGeometry
public import NonparametricBayes.Posterior.Atom
public import Mathlib.Probability.UniformOn

/-! # A finite experiment with posterior mass one half off the truth
GV (2017), Theorem 8.19, p. 207. The mixture of all point masses has
the same law as the null. A third kind of parameter serves as a center
and receives zero prior mass.
-/
@[expose] public section
noncomputable section
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.TwoMetricCounterexample
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]

theorem measurableSet_all_events (s : Set (Bool ⊕ X)) : MeasurableSet s :=
  measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩

def laws (P : Measure X) (x₀ : X) : Kernel (Bool ⊕ X) X where
  toFun := Sum.elim (fun b => if b then P else Measure.dirac x₀) Measure.dirac
  measurable' := fun _ _ => measurableSet_all_events _

instance isMarkovKernel_laws (P : Measure X) [IsProbabilityMeasure P] (x₀ : X) :
    IsMarkovKernel (laws P x₀) := by
  constructor
  rintro (b|x)
  · cases b
    · exact Measure.dirac.isProbabilityMeasure
    · exact inferInstanceAs (IsProbabilityMeasure P)
  exact Measure.dirac.isProbabilityMeasure

/-- The prior that puts mass one half on the truth `origin` and spreads the other half over the
leaves according to `P`. -/
def prior (P : Measure X) : Measure (Bool ⊕ X) :=
  ENNReal.ofReal (1/2) • Measure.dirac origin +
  ENNReal.ofReal (1/2) • P.map Sum.inr

theorem half_add_half_eq_one :
    ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),add_halves,ENNReal.ofReal_one]

instance isProbabilityMeasure_prior (P : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (prior P) := by
  constructor
  rw [prior,add_apply,smul_apply,smul_apply,
    Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,measure_univ,
    measure_univ,smul_eq_mul,mul_one,half_add_half_eq_one]

theorem measure_prior_singleton_eq (P : Measure X) : prior P {origin} = ENNReal.ofReal (1/2) := by
  have he : (@Sum.inr Bool X) ⁻¹' {origin} = ∅ := by ext; simp [origin]
  rw [prior,add_apply,smul_apply,smul_apply,
    Measure.map_apply measurable_inr (measurableSet_all_events _),he]
  simp

theorem lintegral_prior_eq_measure_singleton (P : Measure X) (x₀ x : X) :
    (∫⁻ θ, laws P x₀ θ {x} ∂prior P) = P {x} := by
  have : MeasurableSingletonClass (Bool ⊕ X) := ⟨fun _ => measurableSet_all_events _⟩
  have hm := (laws P x₀).measurable_coe (measurableSet_singleton x)
  rw [prior,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac, lintegral_map hm measurable_inr,smul_eq_mul,smul_eq_mul]
  have h : (fun y => laws P x₀ (.inr y) {x}) = ({x} : Set X).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext y
    exact Measure.dirac_apply y _
  rw [h,lintegral_indicator (measurableSet_singleton _),setLIntegral_one]
  change ENNReal.ofReal (1/2)*P {x} + ENNReal.ofReal (1/2)*P {x} = _
  rw [← add_mul,half_add_half_eq_one,one_mul]

theorem measure_singleton_origin_eq {P : Measure X} [IsProbabilityMeasure P] {x₀ : X}
    {R : Kernel X (Bool ⊕ X)} [IsMarkovKernel R] (hr : IsPosterior (prior P) (laws P x₀) R)
    {x : X} (hx : P {x} ≠ 0) : R x {origin} = ENNReal.ofReal (1/2) := by
  have : MeasurableSingletonClass (Bool ⊕ X) := ⟨fun _ => measurableSet_all_events _⟩
  rw [hr.apply_atom_eq ((lintegral_prior_eq_measure_singleton P x₀ x).trans_ne hx)
      (measurableSet_all_events _),
    Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    measure_prior_singleton_eq,lintegral_prior_eq_measure_singleton]
  exact ENNReal.mul_div_cancel_right hx (measure_ne_top _ _)

end NonparametricBayes.TwoMetricCounterexample
