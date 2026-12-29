/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseCDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Quantile convergence at a full-support atomless law
Castillo (2017), Theorem 3, pp. 2080–2081. Finite-coordinate
Gaussian convergence will be realized pointwise at each input
strictly between zero and one.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

theorem cdf_strictMono_of_volume_ac {P : Measure ℝ} [IsProbabilityMeasure P]
    (h : volume ≪ P) : StrictMono (cdf P) := by
  intro x y hxy
  rw [cdf_eq_real,cdf_eq_real]
  have hp : 0 < P.real (Ioc x y) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro he
    have hh := h he
    rw [Real.volume_Ioc] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hh
  have hd : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  have he : Iic x ∪ Ioc x y = Iic y := by
    ext a
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · rintro (h|h)
      · exact h.trans hxy.le
      exact h.2
    exact fun h => (le_or_gt a x).imp_right fun ha => ⟨ha,h⟩
  rw [← he,measureReal_union hd measurableSet_Ioc]
  exact lt_add_of_pos_right _ hp

theorem tendsto_inverseCDF_limit {P : ProbabilityMeasure ℝ} {Q : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto Q atTop (𝓝 P)) (ha : (P : Measure ℝ) ≪ volume)
    (hb : volume ≪ (P : Measure ℝ)) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => inverseCDF (Q n) u) atTop (𝓝 (inverseCDF P u)) := by
  apply tendsto_inverseCDF _ (cdf_strictMono_of_volume_ac hb) hu
  intro x
  have hf : (P : Measure ℝ) (frontier (Iic x)) = 0 :=
    ha (measure_mono_null (frontier_Iic_subset x) (measure_singleton _))
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hf
  simp_rw [cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem tendsto_inverseCDF_normal {Q : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto Q atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)))
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => inverseCDF (Q n) u) atTop (𝓝 (inverseCDF (gaussianReal 0 1) u)) :=
  tendsto_inverseCDF_limit h (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hu

end NonparametricBayes
