/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.MatchedUpdate

/-! # A measurable version of the exponential error
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. When the conditional moment and the shifted evidence ratio are observed, the log error can be chosen measurably. The transform itself remains extended-valued.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

def logError (c : ℝ) (x y : ℝ≥0∞) :=
  if y ∈ Ioo (0:ℝ≥0∞) ∞ then log (x/y).toReal-c else 0

theorem measurable_logError {Y : Type*} [MeasurableSpace Y] {f g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (c : ℝ) :
    Measurable (fun y => logError c (f y) (g y)) :=
  Measurable.ite (hg measurableSet_Ioo)
    ((hf.div hg).ennreal_toReal.log.sub measurable_const) measurable_const

theorem error_valid {c e : ℝ} {x y : ℝ≥0∞} (he : x = ENNReal.ofReal (exp (c+e))*y) :
    |logError c x y| ≤ |e| ∧ x = ENNReal.ofReal (exp (c+logError c x y))*y := by
  by_cases hy : y ∈ Ioo (0:ℝ≥0∞) ∞
  · have hh : logError c x y = e := by
      rw [logError,ite_eq_left hy,he,ENNReal.mul_div_cancel_right hy.1.ne' hy.2.ne,
        ENNReal.toReal_ofReal (exp_pos _).le,log_exp,add_sub_cancel_left]
    rw [hh]
    exact ⟨le_rfl,he⟩
  rw [logError,ite_eq_right hy,abs_zero,add_zero]
  refine ⟨abs_nonneg _,?_⟩
  by_cases h : y = 0
  · simp [he,h]
  have ht : y = ⊤ := by
    by_contra hn
    exact hy ⟨pos_iff_ne_zero.mpr h,lt_top_iff_ne_top.mpr hn⟩
  rw [he,ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']

theorem observe_expansion {I : Type*} {l : Filter I} {x y : I → ℝ≥0∞} {c : ℝ}
    (h : ∃ e : I → ℝ, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, x i = ENNReal.ofReal (exp (c+e i))*y i) :
    Tendsto (fun i => logError c (x i) (y i)) l (𝓝 0) ∧
    ∀ᶠ i in l, x i = ENNReal.ofReal (exp (c+logError c (x i) (y i)))*y i := by
  obtain ⟨e,he,hh⟩ := h
  refine ⟨?_,hh.mono fun _ hi => (error_valid hi).2⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp he) (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hh] with i hi
  simpa only [Real.norm_eq_abs] using (error_valid hi).1

theorem conditional_measurable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (K : Kernel Y X) [IsMarkovKernel K] {S : Set X} (hs : MeasurableSet S)
    {f : Y → X → ℝ} (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (fun y => moment (K y) S t (f y)/K y S) := by
  refine Measurable.div ?_ (K.measurable_coe hs)
  simp_rw [moment,← lintegral_indicator hs]
  exact (((expo_measurable t).comp hf).indicator (measurable_snd hs)).lintegral_kernel_prod_right'
    (κ := K)

end NonparametricBayes.FractionalPosterior
