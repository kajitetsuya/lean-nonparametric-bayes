/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.NormalQuantiles
public import NonparametricBayes.Coverage.ExactQuantile
public import NonparametricBayes.Consistency.OuterLimit

/-! # Random posterior quantiles at strictly crossing limits
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20 and 43. Generalized inverse quantiles are used for the approximating laws, which may have atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {I : Type*} {l : Filter I} {P : I → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} {p q : ℝ}

theorem cdf_inverseCDF_eq (ha : (Q : Measure ℝ) ≪ volume) (hp : p ∈ Ioo (0:ℝ) 1) :
    cdf (Q : Measure ℝ) (inverseCDF Q p) = p :=
  CredibleInterval.cdf_inverseCDF_eq hp (ha (measure_singleton _))

theorem inverseCDF_lt_inverseCDF (ha : (Q : Measure ℝ) ≪ volume) (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (h : p < q) : inverseCDF Q p < inverseCDF Q q := by
  by_contra! he
  have ht := (inverseCDF_le_iff_le_cdf Q hq _).mp he
  rw [cdf_inverseCDF_eq ha hp] at ht
  exact h.not_ge ht

theorem tendsto_cdf (h : Tendsto P l (𝓝 Q)) (ha : (Q : Measure ℝ) ≪ volume) (x : ℝ) :
    Tendsto (fun i => cdf (P i) x) l (𝓝 (cdf Q x)) := by
  have he : (Q : Measure ℝ) (frontier (Iic x)) = 0 :=
    ha (measure_mono_null (frontier_Iic_subset x) (measure_singleton _))
  simp_rw [cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h he)

theorem tendsto_inverseCDF (h : Tendsto P l (𝓝 Q)) (ha : (Q : Measure ℝ) ≪ volume)
    (hb : volume ≪ (Q : Measure ℝ)) (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => inverseCDF (P i) p) l (𝓝 (inverseCDF Q p)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha'
    have hh : cdf Q a < p :=
        lt_of_not_ge fun he => ha'.not_ge ((inverseCDF_le_iff_le_cdf Q hp a).mpr he)
    exact ((tendsto_cdf h ha a).eventually (gt_mem_nhds hh)).mono fun i hi =>
      lt_of_not_ge fun he => hi.not_ge ((inverseCDF_le_iff_le_cdf (P i) hp a).mp he)
  intro b hb'
  obtain ⟨a,h₁,h₂⟩ := exists_between hb'
  have hh :=
      ((inverseCDF_le_iff_le_cdf Q hp _).mp le_rfl).trans_lt (cdf_strictMono_of_volume_ac hb h₁)
  exact ((tendsto_cdf h ha a).eventually (lt_mem_nhds hh)).mono fun i hi =>
    ((inverseCDF_le_iff_le_cdf (P i) hp a).mpr hi.le).trans_lt h₂

theorem measurable_inverseCDF {X : Type*} [MeasurableSpace X] (K : Kernel X ℝ)
    [IsMarkovKernel K] (hp : p ∈ Ioo (0:ℝ) 1) :
    Measurable (fun x => inverseCDF (K x) p) := by
  apply measurable_of_Iic
  intro a
  simp only [preimage,mem_Iic,inverseCDF_le_iff_le_cdf _ hp,cdf_eq_real,measureReal_def]
  exact measurableSet_le measurable_const (K.measurable_coe measurableSet_Iic).ennreal_toReal

end NonparametricBayes.FractionalPosterior
