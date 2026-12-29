/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseCDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Exact nominal content for symmetric intervals
The inverse distribution function attains its target whenever the chosen quantile has no atom. See GV (2017), §12.4, pp. 383–387 for the Gaussian setting.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

theorem cdf_inverseCDF_eq {P : Measure ℝ} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hz : P {inverseCDF P p} = 0) : cdf P (inverseCDF P p) = p := by
  let z := inverseCDF P p
  refine le_antisymm (le_of_not_gt fun ht => ?_) ((inverseCDF_le_iff_le_cdf P hp _).mp le_rfl)
  have hs : Ioo p (cdf P z) ⊆ inverseCDF P ⁻¹' {z} ∩ Ioo (0:ℝ) 1 := by
    intro u hu
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans hu.1,hu.2.trans_le (cdf_le_one _ _)⟩
    refine ⟨le_antisymm ((inverseCDF_le_iff_le_cdf P hu' z).mpr hu.2.le) ?_,hu'⟩
    exact (inverseCDF_le_iff_le_cdf P hp _).mpr
      (hu.1.le.trans ((inverseCDF_le_iff_le_cdf P hu' _).mp le_rfl))
  change P {z} = 0 at hz
  have he := congrArg (fun Q : Measure ℝ => Q {z}) (map_inverseCDF_eq P)
  simp only [Measure.map_apply (measurable_inverseCDF _) (measurableSet_singleton z),
    openUniform,Measure.restrict_apply ((measurable_inverseCDF _) (measurableSet_singleton z)),
    hz] at he
  have hh := measure_mono_null hs he
  rw [Real.volume_Ioo] at hh
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne' hh

def nominal (z : ℝ) := gaussianReal 0 1 (Icc (-z) z)

theorem exists_nominal_eq {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ z : ℝ, 0 < z ∧ nominal z = ENNReal.ofReal p := by
  let P := gaussianReal 0 1
  let Q := P.map (fun x => |x|)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : ℝ => |x|) P by fun_prop)).mpr inferInstance
  have hz (a : ℝ) : Q {a} = 0 := by
    rw [show Q = P.map (fun x => |x|) from rfl,Measure.map_apply (by fun_prop)
      (measurableSet_singleton a)]
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    refine measure_mono_null (t := ({a,-a} : Set ℝ)) ?_ (((Set.finite_singleton _).insert _).measure_zero volume)
    intro x hx
    change |x| = a at hx
    rcases le_total 0 x with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hx)
    exact Or.inr (by rw [← hx,abs_of_nonpos h,neg_neg];rfl)
  let z := inverseCDF Q p
  have he : nominal z = ENNReal.ofReal p := by
    have hh := ofReal_cdf Q z
    rw [cdf_inverseCDF_eq hp (hz _)] at hh
    unfold Q at hh
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => |x|) ⁻¹' Iic z = Icc (-z) z by ext x;exact abs_le] at hh
    exact hh.symm
  refine ⟨z,lt_of_not_ge (fun h => ?_),he⟩
  have ht : nominal z = 0 := by
    refine measure_mono_null (t := ({0} : Set ℝ)) ?_
      (gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _))
    intro x hx
    exact show x = 0 by linarith [hx.1,hx.2]
  exact (ENNReal.ofReal_pos.mpr hp.1).ne' (he.symm.trans ht)

end NonparametricBayes.CredibleInterval
