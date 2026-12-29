/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.EntropyTransfer
public import NonparametricBayes.Variational.VariationalValue
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Price of using a single component of a mixture
Nieman and Szabó, arXiv:2504.03321v1, Appendix A.4, PDF
pp. 23–24. A lower bound by a multiple of one component
suffices. No mutual singularity or discreteness is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ : Type*} [MeasurableSpace Θ]
    {Q R S : Measure Θ} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] {u : ℝ}

omit [IsProbabilityMeasure R] [IsProbabilityMeasure S] in
theorem absolutelyContinuous_dominated_component (h : ENNReal.ofReal (exp (-u)) • S ≤ R) : S ≪ R :=
  (Measure.AbsolutelyContinuous.rfl.smul_right
    (ENNReal.ofReal_pos.mpr (exp_pos (-u))).ne').trans (Measure.absolutelyContinuous_of_le h)

theorem ae_dominated_component_ratio_le (h : ENNReal.ofReal (exp (-u)) • S ≤ R) :
    ∀ᵐ x ∂Q, ENNReal.ofReal (exp (-u)) * S.rnDeriv Q x ≤ R.rnDeriv Q x := by
  let z := ENNReal.ofReal (exp (-u))
  have hz : z ≠ ∞ := ENNReal.ofReal_ne_top
  have hi : IsFiniteMeasure (z • S) := isFiniteMeasure_of_le R h
  have hd : IsFiniteMeasure (R - z • S) := isFiniteMeasure_of_le R Measure.sub_le
  have he := Measure.rnDeriv_add (R-z • S) (z • S) Q
  rw [Measure.sub_add_cancel_of_le (show z • S ≤ R from h)] at he
  filter_upwards [he,Measure.rnDeriv_smul_left_of_ne_top' S Q hz] with x hx hs
  rw [hx,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  exact le_add_self

theorem ae_llr_le_llr_add (h : ENNReal.ofReal (exp (-u)) • S ≤ R) (hq : Q ≪ S) :
    ∀ᵐ x ∂Q, llr Q R x ≤ llr Q S x + u := by
  have hr := hq.trans (absolutelyContinuous_dominated_component h)
  filter_upwards [ae_dominated_component_ratio_le (Q := Q) h,exp_neg_llr hr,exp_neg_llr hq,
    Measure.rnDeriv_ne_top R Q] with x hx he hf ht
  have hh := ENNReal.toReal_mono ht hx
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,← he,← hf,← exp_add] at hh
  linarith [exp_le_exp.mp hh]

theorem component_kl_le (h : ENNReal.ofReal (exp (-u)) • S ≤ R) (hu : 0 ≤ u) :
    klDiv Q R ≤ klDiv Q S + ENNReal.ofReal u := by
  by_cases ht : klDiv Q S = ∞
  · simp [ht]
  obtain ⟨hq,hi⟩ := klDiv_ne_top_iff.mp ht
  have hr := hq.trans (absolutelyContinuous_dominated_component h)
  have hj : Integrable (llr Q R) Q := by
    refine integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable ?_
      (ae_llr_le_llr_add h hq)
      (Measure.integrable_toReal_rnDeriv (μ := R) (ν := Q)).neg (hi.add (integrable_const u))
    filter_upwards [exp_neg_llr hr] with x hx
    change -(R.rnDeriv Q x).toReal ≤ llr Q R x
    rw [← hx]
    linarith [add_one_le_exp (-llr Q R x)]
  rw [← ENNReal.toReal_le_toReal (klDiv_ne_top hr hj)
    (ENNReal.add_ne_top.mpr ⟨ht,ENNReal.ofReal_ne_top⟩),ENNReal.toReal_add ht ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hu,toReal_klDiv_of_measure_eq hr (by simp),
    toReal_klDiv_of_measure_eq hq (by simp)]
  have he := integral_mono_ae hj (hi.add (integrable_const u)) (ae_llr_le_llr_add h hq)
  simpa only [Pi.add_apply,integral_add hi (integrable_const u),integral_const,probReal_univ,one_smul] using he

theorem selected_component_kl_le {V : Measure Θ} [IsProbabilityMeasure V]
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞)
    (hsel : variationalValue Q (z • R) ≤ variationalValue V (z • R))
    (h : ENNReal.ofReal (exp (-u)) • S ≤ R) (hu : 0 ≤ u) :
    klDiv V R ≤ klDiv Q S + ENNReal.ofReal u :=
  ((variationalValue_le_variationalValue_iff_klDiv_le_klDiv Q V R hz).mp hsel).trans
      (component_kl_le h hu)

end NonparametricBayes
