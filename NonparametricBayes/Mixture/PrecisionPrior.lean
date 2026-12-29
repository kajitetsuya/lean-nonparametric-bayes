/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.CauchyObstruction
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # An exponential prior for scalar precision
GV (2017), equations (9.6)–(9.8), p. 240. The bounds hold for
every s>0 and 0<t<1 with κ=2. The prior lives on strictly
positive precisions.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

def unitPrecision : Measure ℝ :=
  profileLaw (volume.restrict (Ioi 0)) (fun x => exp (-x))

theorem isUnitDensity_restrict : IsUnitDensity (volume.restrict (Ioi (0:ℝ))) (fun x => exp (-x)) :=
  ⟨by fun_prop,ae_of_all _ fun _ => (exp_pos _).le,integrableOn_exp_neg_Ioi 0,
    integral_exp_neg_Ioi_zero⟩

theorem isProbabilityMeasure_unitPrecision : IsProbabilityMeasure unitPrecision :=
  isUnitDensity_restrict.isProbabilityMeasure_profileLaw

theorem precision_positive : ∀ᵐ x ∂unitPrecision, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem absolutelyContinuous_unitPrecision : unitPrecision ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem measureReal_unitPrecision_eq_exp_neg {s : ℝ} (hs : 0 < s) :
    unitPrecision.real (Ioi s) = exp (-s) := by
  rw [unitPrecision,
      isUnitDensity_restrict.measureReal_profileLaw_eq_integral_restrict measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hs.le),integral_exp_neg_Ioi]

theorem measureReal_unitPrecision_le_exp_neg {s : ℝ} (hs : 0 < s) :
    unitPrecision.real (Ici s) ≤ exp (-s) := by
  have he : Ioi s =ᵐ[unitPrecision] Ici s := absolutelyContinuous_unitPrecision.ae_le Ioi_ae_eq_Ici
  exact le_of_eq
      ((congrArg ENNReal.toReal (measure_congr he.symm)).trans
        (measureReal_unitPrecision_eq_exp_neg hs))

theorem measureReal_unitPrecision_le {s : ℝ} (hs : 0 < s) :
    unitPrecision.real (Iic s) ≤ s := by
  have hi := isProbabilityMeasure_unitPrecision
  have he := measureReal_add_measureReal_compl (μ := unitPrecision)
    (measurableSet_Iic (a := s))
  rw [compl_Iic,measureReal_unitPrecision_eq_exp_neg hs,probReal_univ] at he
  linarith [add_one_le_exp (-s)]

theorem sub_le_measureReal_unitPrecision {s u : ℝ} (hs : 0 < s) (hu : s < u) :
    (u-s)*exp (-u) ≤ unitPrecision.real (Ioo s u) := by
  rw [unitPrecision,
      isUnitDensity_restrict.measureReal_profileLaw_eq_integral_restrict measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (show Ioo s u ⊆ Ioi 0 from
      fun _ hx => hs.trans hx.1)]
  have hh : IntegrableOn (fun x => exp (-x)) (Ioo s u) :=
    (integrableOn_exp_neg_Ioi s).mono_set Ioo_subset_Ioi_self
  calc
    _ = ∫ _ : ℝ in Ioo s u, exp (-u) := by
      rw [setIntegral_const,volume_real_Ioo_of_le hu.le,smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) hh measurableSet_Ioo
      fun _ hx => exp_le_exp.mpr (neg_le_neg hx.2.le)

theorem exp_le_measureReal_unitPrecision {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) 1) :
    s*t*exp (-2*s) ≤ unitPrecision.real (Ioo s (s*(1+t))) := by
  have he := mul_pos hs ht.1
  refine le_trans ?_ (sub_le_measureReal_unitPrecision hs (u := s*(1+t)) (by linarith))
  rw [show s*(1+t)-s = s*t by ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [mul_lt_mul_of_pos_left ht.2 hs])) he.le

end NonparametricBayes
