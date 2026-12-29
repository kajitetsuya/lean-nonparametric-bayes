/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PrecisionPrior
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Support

/-! # An inverse-exponential variance distribution
GV (2017), §9.4, pp. 240–241. In dimension one the spectrum
of the precision matrix is the singleton reciprocal variance.
The law has a continuous positive density on the positive axis.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

def variancePrior := unitPrecision.map (fun x => x⁻¹)

def inverseWeight (x : ℝ) := (x^2)⁻¹*exp (-x⁻¹)

theorem inverseWeight_pos {x : ℝ} (hx : 0 < x) : 0 < inverseWeight x := by
  unfold inverseWeight
  positivity

theorem continuousOn_inverseWeight : ContinuousOn inverseWeight (Ioi 0) := by
  have h (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : x ≠ 0 := ne_of_gt hx
  unfold inverseWeight
  exact ((continuousOn_id.pow 2).inv₀ fun x hx => pow_ne_zero 2 (h x hx)).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_id.inv₀ h).neg)

theorem isProbabilityMeasure_variancePrior : IsProbabilityMeasure variancePrior := by
  have hi := isProbabilityMeasure_unitPrecision
  constructor
  rw [variancePrior,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

theorem variancePrior_positive : ∀ᵐ x ∂variancePrior, 0 < x := by
  unfold variancePrior
  exact (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr
    (precision_positive.mono fun _ hx => inv_pos.mpr hx)

theorem variancePrior_eq_profileLaw :
    variancePrior = profileLaw (volume.restrict (Ioi 0)) inverseWeight := by
  ext S hS
  have hm : Measurable (fun x : ℝ => x⁻¹) := by fun_prop
  have he : (fun x : ℝ => x⁻¹) ⁻¹' S ∩ Ioi 0 = (fun x : ℝ => x⁻¹) '' (S ∩ Ioi 0) := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨x⁻¹,⟨hx,inv_pos.mpr hx'⟩,inv_inv _⟩
    rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact ⟨by simpa using hy,inv_pos.mpr hy'⟩
  rw [variancePrior,Measure.map_apply hm hS,unitPrecision,profileLaw,profileLaw,
    withDensity_apply _ (hS.preimage hm),withDensity_apply _ hS,
    Measure.restrict_restrict (hS.preimage hm),Measure.restrict_restrict hS,he]
  have hd (x : ℝ) (hx : x ∈ S ∩ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) (S ∩ Ioi 0) x :=
    hasDerivWithinAt_inv (ne_of_gt hx.2) _
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (hS.inter measurableSet_Ioi) hd
    inv_injective.injOn]
  exact lintegral_congr (fun x => by
    rw [abs_neg,abs_of_nonneg (by positivity),inverseWeight,ENNReal.ofReal_mul (by positivity)])

theorem map_inv_eq_unitPrecision : variancePrior.map (fun x => x⁻¹) = unitPrecision := by
  rw [variancePrior,Measure.map_map (by fun_prop) (by fun_prop)]
  simp

theorem measureReal_variancePrior_eq_measureReal_unitPrecision {s : Set ℝ} (hs : MeasurableSet s) :
    variancePrior.real ((fun v => v⁻¹) ⁻¹' s) = unitPrecision.real s := by
  rw [measureReal_def,← Measure.map_apply (by fun_prop) hs,map_inv_eq_unitPrecision]
  rfl

theorem variancePrior_spectrum {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) 1) :
    variancePrior.real {v | s ≤ v⁻¹} ≤ exp (-s) ∧
    variancePrior.real {v | v⁻¹ ≤ s} ≤ s ∧
    s*t*exp (-2*s) ≤ variancePrior.real {v | s < v⁻¹ ∧ v⁻¹ < s*(1+t)} := by
  exact ⟨(measureReal_variancePrior_eq_measureReal_unitPrecision measurableSet_Ici).trans_le
      (measureReal_unitPrecision_le_exp_neg hs),
    (measureReal_variancePrior_eq_measureReal_unitPrecision measurableSet_Iic).trans_le
      (measureReal_unitPrecision_le hs),
    (exp_le_measureReal_unitPrecision hs ht).trans_eq
      (measureReal_variancePrior_eq_measureReal_unitPrecision measurableSet_Ioo).symm⟩

theorem measure_variancePrior_Ioo_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < variancePrior (Ioo a b) := by
  have hb := ha.trans hab
  have hs : (fun v : ℝ => v⁻¹) ⁻¹' Ioo b⁻¹ a⁻¹ ⊆ Ioo a b := by
    intro v hv
    have hv' := inv_pos.mp ((inv_pos.mpr hb).trans hv.1)
    exact ⟨(inv_lt_inv₀ hv' ha).mp hv.2,(inv_lt_inv₀ hb hv').mp hv.1⟩
  have hu := (inv_lt_inv₀ hb ha).mpr hab
  have ht := (mul_pos (sub_pos.mpr hu) (exp_pos _)).trans_le (sub_le_measureReal_unitPrecision
    (inv_pos.mpr hb) hu)
  rw [← measureReal_variancePrior_eq_measureReal_unitPrecision measurableSet_Ioo] at ht
  exact (ENNReal.toReal_pos_iff.mp ht).1.trans_le (measure_mono hs)

theorem one_mem_interior_support_variancePrior : (1:ℝ) ∈ interior variancePrior.support := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Ioi_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)) ?_)
  intro x hx
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have h₀ : 0 < x := hx
  refine (measure_variancePrior_Ioo_pos (a := max a (x/2)) (b := b)
    (by positivity) ((max_lt ha (by linarith)).trans hb)).trans_le (measure_mono ?_)
  exact (Ioo_subset_Ioo (le_max_left _ _) le_rfl).trans hs

end NonparametricBayes
