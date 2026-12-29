/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PositivePosterior
public import NonparametricBayes.Semiparametric.FractionalExperiment

/-! # The square of a shrinking Gaussian-location parameter
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF p. 20. Every interior posterior quantile is strictly positive. The parameter posterior and its square have no atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

variable {s a : ℝ}

def squarePosterior (s a : ℝ) := scalarKernel (narrow s⁻¹) (normal_weight_measurable s)
  (a^2) (show Measurable (fun x : ℝ => x^2) by fun_prop)

theorem isMarkovKernel_squarePosterior (s a : ℝ) : IsMarkovKernel (squarePosterior s a) := by
  unfold squarePosterior; infer_instance
attribute [instance] isMarkovKernel_squarePosterior

theorem squarePosterior_eq_map_sq (s a y : ℝ) :
    squarePosterior s a y =
      (posterior (narrow s⁻¹) (normalWeight s y) (a^2) (narrow s⁻¹)).map (fun x => x^2) :=
  scalarKernel_apply _ _ _ _ _

theorem square_support (hs : 0 < s) (ha : 0 < a) (y : ℝ) :
    ∀ᵐ z ∂squarePosterior s a y, z ∈ Ioo 0 (s⁻¹^2) := by
  rw [squarePosterior_eq_map_sq]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioo).mpr ?_
  have he := gaussian_evidence_mem_Ioo hs (sq_pos_of_pos ha) y (narrow s⁻¹)
  apply (absolutelyContinuous_weightedUpdate he).ae_le
  filter_upwards [narrow_support (inv_pos.mpr hs)] with x hx
  exact ⟨sq_pos_of_pos hx.1,pow_lt_pow_left₀ hx.2 hx.1.le (by decide)⟩

theorem measure_squarePosterior_singleton_eq_zero (hs : 0 < s) (ha : 0 < a) (y z : ℝ) :
    squarePosterior s a y {z} = 0 := by
  rw [squarePosterior_eq_map_sq,Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  have he := gaussian_evidence_mem_Ioo hs (sq_pos_of_pos ha) y (narrow s⁻¹)
  apply (absolutelyContinuous_weightedUpdate he).trans
      (absolutelyContinuous_narrow (inv_pos.mpr hs))
  refine measure_mono_null (t := ({√z,-√z} : Set ℝ)) ?_
    (((Set.finite_singleton _).insert _).measure_zero volume)
  intro x hx
  change x^2 = z at hx
  rw [← hx,sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  exact Or.inr (by rw [abs_of_nonpos h,neg_neg];rfl)

theorem inverseCDF_mem_Ioc_zero (hs : 0 < s) (ha : 0 < a) (y : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    inverseCDF (squarePosterior s a y) p ∈ Ioc (0:ℝ) (s⁻¹^2) := by
  have hl : squarePosterior s a y (Iic 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((square_support hs ha y).mono fun _ hx => hx.1.not_ge)
  have hu : squarePosterior s a y (Iic (s⁻¹^2))ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((square_support hs ha y).mono fun _ hx =>
      notMem_compl_iff.mpr hx.2.le)
  constructor
  · by_contra! hh
    have ht := (inverseCDF_le_iff_le_cdf _ hp 0).mp hh
    rw [cdf_eq_real,measureReal_def,hl,ENNReal.toReal_zero] at ht
    exact hp.1.not_ge ht
  rw [inverseCDF_le_iff_le_cdf _ hp,cdf_eq_real,← compl_compl (Iic (s⁻¹^2)),measureReal_compl
    measurableSet_Iic.compl,probReal_univ,measureReal_def,hu,ENNReal.toReal_zero,sub_zero]
  exact hp.2.le

end NonparametricBayes.FractionalPosterior
