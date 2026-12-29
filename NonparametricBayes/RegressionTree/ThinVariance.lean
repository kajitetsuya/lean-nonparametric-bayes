/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.RandomTreeRisk
public import Mathlib.MeasureTheory.Measure.Support

/-! # A fixed compactly supported variance prior with very little mass near one
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4 and (P3*), PDF p. 35 and Appendix A.5, p. 57.
The law is equivalent to Lebesgue measure on its interval, which
contains the true variance in its interior. The numerical value of
the density at the truth is immaterial.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

def base (a b : ℝ) := (volume : Measure ℝ).restrict (Icc a b)
def hole (v : ℝ) := ENNReal.ofReal (exp (-((v-1)^4)⁻¹))
def mass (a b : ℝ) := ∫⁻ v, hole v ∂base a b
/-- The normalized prior on `[a, b]` with density proportional to `exp (-1 / (v - 1) ^ 4)`, which
is very small near one. -/
def variancePrior (a b : ℝ) := weightedUpdate (base a b) hole (Measure.dirac 1)

theorem isFiniteMeasure_base (a b) : IsFiniteMeasure (base a b) := by
  unfold base;infer_instance

theorem isProbabilityMeasure_variancePrior (a b) : IsProbabilityMeasure (variancePrior a b) := by
  unfold variancePrior;infer_instance

attribute [local instance] isFiniteMeasure_base isProbabilityMeasure_variancePrior

theorem hole_measurable : Measurable hole := by unfold hole;fun_prop

variable {a b : ℝ}

theorem mass_good_mem_Ioo (hab : a < b) : mass a b ∈ Ioo 0 ∞ := by
  constructor
  · by_contra! he
    have h := (lintegral_eq_zero_iff hole_measurable).mp
      (show (∫⁻ x, hole x ∂base a b) = 0 from nonpos_iff_eq_zero.mp he)
    have hu : base a b univ = 0 := by
      refine measure_mono_null (fun x _ => ?_) (ae_iff.mp h)
      exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    rw [base,Measure.restrict_apply_univ,Real.volume_Icc] at hu
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hu
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) ?_) ?_
  · exact fun x => ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (by positivity : 0 ≤ (x-1)^4))))
  rw [lintegral_one];exact measure_lt_top _ _

theorem absolutelyContinuous_base (hab : a < b) : base a b ≪ variancePrior a b := by
  refine Measure.AbsolutelyContinuous.mk fun S hS he => ?_
  have hm := mass_good_mem_Ioo hab
  rw [variancePrior,weightedUpdate_apply hm hS] at he
  have hz : (∫⁻ v in S, hole v ∂base a b) = 0 := by
    have hh := congrArg (fun t : ℝ≥0∞ => t * mass a b) he
    change (∫⁻ v in S, hole v ∂base a b) / mass a b * mass a b = 0 * mass a b at hh
    rwa [ENNReal.div_mul_cancel hm.1.ne' hm.2.ne,zero_mul] at hh
  have hh := (lintegral_eq_zero_iff hole_measurable).mp hz
  rw [← Measure.restrict_apply_univ]
  refine measure_mono_null (fun x _ => ?_) (ae_iff.mp hh)
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'

theorem variance_support (hab : a < b) : (variancePrior a b).support = Icc a b := by
  have ha : variancePrior a b ≪ base a b :=
      absolutelyContinuous_weightedUpdate (mass_good_mem_Ioo hab)
  refine Subset.antisymm (ha.support_mono.trans ?_) ?_
  · unfold base
    exact Measure.support_restrict_subset.trans (by rw [isClosed_Icc.closure_eq];exact inter_subset_left)
  refine Subset.trans ?_ (absolutelyContinuous_base hab).support_mono
  rw [← closure_Ioo hab.ne]
  refine closure_minimal ?_ Measure.isClosed_support
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro U hu
  have hv := Ioo_mem_nhds hx.1 hx.2
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu hv)
  refine lt_of_lt_of_le ?_ (measure_mono (μ := base a b) (he.trans inter_subset_left))
  rw [base,Measure.restrict_apply measurableSet_ball,
    inter_eq_self_of_subset_left (he.trans (inter_subset_right.trans Ioo_subset_Icc_self))]
  exact Metric.measure_ball_pos _ _ hr

def nearOne (h : ℝ) := {v : ℝ | |v-1| ≤ h}

theorem measurableSet_nearOne (h : ℝ) : MeasurableSet (nearOne h) :=
  measurableSet_le (by fun_prop) measurable_const

theorem measure_variancePrior_nearOne_le (hab : a < b) {h : ℝ} (hh : 0 < h) :
    variancePrior a b (nearOne h) ≤
      ENNReal.ofReal (exp (-(h^4)⁻¹))*base a b univ / mass a b := by
  rw [variancePrior,weightedUpdate_apply (mass_good_mem_Ioo hab) (measurableSet_nearOne _)]
  refine ENNReal.div_le_div_right ?_ _
  refine le_trans (b := ∫⁻ _v in nearOne h, ENNReal.ofReal (exp (-(h^4)⁻¹)) ∂base a b) ?_ ?_
  · refine lintegral_mono_ae ?_
    have he : ∀ᵐ v ∂base a b, v ≠ 1 := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (measurableSet_nearOne h)] with v hv hu
    have hp : 0 < |v-1| := abs_pos.mpr (sub_ne_zero.mpr hv)
    have h₁ := pow_le_pow_left₀ hp.le (show |v-1| ≤ h from hu) 4
    have he' : |v-1|^4 = (v-1)^4 := by
      rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs,← pow_mul]
    rw [he'] at h₁
    have hz : 0 < (v-1)^4 := by rw [← he'];positivity
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (neg_le_neg ((inv_le_inv₀ (by positivity) hz).mpr h₁)))
  rw [setLIntegral_const]
  exact mul_le_mul' le_rfl (measure_mono (subset_univ _))

end NonparametricBayes.RegressionTree
