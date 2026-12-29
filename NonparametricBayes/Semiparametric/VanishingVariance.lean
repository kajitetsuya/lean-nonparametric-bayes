/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CorrectedInterval
public import NonparametricBayes.Consistency.DiracLimit

/-! # A boundary case with continuous posterior distributions
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. If the limiting variance in (25)–(26) can be zero, shrinking positive uniform laws satisfy the weak limit but miss zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

def narrow (d : ℝ) := openUniform.map (d * ·)

theorem isProbabilityMeasure_narrow (d : ℝ) : IsProbabilityMeasure (narrow d) :=
  (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (d * ·) openUniform by fun_prop)).mpr
    isProbabilityMeasure_openUniform
attribute [instance] isProbabilityMeasure_narrow

theorem narrow_support {d : ℝ} (hd : 0 < d) : ∀ᵐ x ∂narrow d, x ∈ Ioo 0 d := by
  unfold narrow
  refine ae_map_iff (by fun_prop) measurableSet_Ioo |>.mpr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact ⟨mul_pos hd hx.1,mul_lt_of_lt_one_right hd hx.2⟩

theorem absolutelyContinuous_narrow {d : ℝ} (hd : 0 < d) : narrow d ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hz => ?_
  rw [narrow,Measure.map_apply (by fun_prop) hA]
  apply Measure.restrict_le_self.absolutelyContinuous
  rw [Real.volume_preimage_mul_left hd.ne',hz,mul_zero]

theorem inverseCDF_pos {d p : ℝ} (hd : 0 < d) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 < inverseCDF (narrow d) p := by
  have hz : narrow d (Iic 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((narrow_support hd).mono fun _ hx => hx.1.not_ge)
  by_contra! h
  have hh := (inverseCDF_le_iff_le_cdf (narrow d) hp 0).mp h
  rw [cdf_eq_real,measureReal_def,hz,ENNReal.toReal_zero] at hh
  exact hp.1.not_ge hh

theorem shapeLimit_narrow {s a d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, 0 < d n)
    (hs : ∀ᶠ n in atTop, 0 < s n*a n)
    (h : Tendsto (fun n => s n*a n*d n) atTop (𝓝 0)) :
    shapeLimit atTop (fun n => narrow (d n)) s a (fun _ => 0) 0 := by
  have he : centered 0 = diracProba 0 := by
    apply Subtype.ext
    exact gaussianReal_zero_var 0
  rw [shapeLimit,he]
  apply tendsto_dirac_of_concentration
  intro U hU
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hU
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hd,hs,h.eventually (gt_mem_nhds hε)] with n hn hp hu
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hx : MeasurePreserving (scaled (s n*a n) 0) (narrow (d n))
      (law (narrow (d n)) (scaled_measurable (s n*a n) 0) : Measure ℝ) :=
    ⟨scaled_measurable _ _,rfl⟩
  have hb : ∀ᵐ x ∂(narrow (d n)), scaled (s n*a n) 0 x ∈ Metric.ball 0 ε := by
    filter_upwards [narrow_support hn] with x ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,scaled,sub_zero,abs_of_pos (mul_pos hp ht.1)]
    exact (mul_lt_mul_of_pos_left ht.2 hp).trans hu
  have hg : ∀ᵐ y ∂(law (narrow (d n)) (scaled_measurable (s n*a n) 0) : Measure ℝ),
      y ∈ Metric.ball 0 ε := (ae_map_iff hx.measurable.aemeasurable measurableSet_ball).mpr hb
  exact hg.mono fun _ hy => notMem_compl_iff.mpr (hB hy)

end NonparametricBayes.FractionalPosterior
