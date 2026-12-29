/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.RadialRange

/-! # Measurable and monotone Gaussian quantile radii
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (3.1)–(3.2), p. 7. Squared radii are defined via the generalized inverse. For finite total variance the quantiles concern the extended squared norm itself.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

variable {v w : ℕ → ℝ≥0} {p : ℝ}

theorem cutoff_le_iff_le_measureReal_standard (w : ℕ → ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    cutoff w p ≤ x ↔ p ≤ (standard ℕ).real {z | radial w z ≤ x} := by
  rw [cutoff,inverseCDF_le_iff_le_cdf _ hp,cdf_eq_real,measureReal_def,radiusLaw,
    Measure.map_apply (radial_measurable _) measurableSet_Iic]
  rfl

theorem cutoff_measurable (hp : p ∈ Ioo (0:ℝ) 1) :
    Measurable (fun w => cutoff w p) := by
  apply measurable_of_Iic
  intro x
  simp only [preimage,mem_Iic,fun w => cutoff_le_iff_le_measureReal_standard w hp x,measureReal_def]
  have hm : MeasurableSet {z : (ℕ → ℝ≥0) × Seq | radial z.1 z.2 ≤ x} :=
    measurableSet_le energy_measurable.ennreal_toReal measurable_const
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left
    (ν := standard ℕ) hm).ennreal_toReal

theorem cutoff_mono (hw : Summable fun i => (w i:ℝ)) (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ w) :
    cutoff v p ≤ cutoff w p := by
  rw [cutoff_le_iff_le_measureReal_standard _ hp]
  refine ((cutoff_le_iff_le_measureReal_standard w hp _).mp le_rfl).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_energy_ne_top hw] with z hz hx
  exact (ENNReal.toReal_mono hz (energy_mono h z)).trans hx

theorem cutoff_pos (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ))
    (hp : p ∈ Ioo (0:ℝ) 1) : 0 < cutoff w p := by
  have hh : standard ℕ {z | radial w z ≤ 0} = 0 := by
    have he := measure_radiusLaw_singleton_eq_zero h₀ hw 0
    rw [radiusLaw,Measure.map_apply (radial_measurable w) (measurableSet_singleton _)] at he
    exact measure_mono_null (fun z hz => le_antisymm hz ENNReal.toReal_nonneg) he
  by_contra! ht
  have h := (cutoff_le_iff_le_measureReal_standard _ hp _).mp ht
  rw [measureReal_def,hh,ENNReal.toReal_zero] at h
  exact hp.1.not_ge h

theorem measure_standard_setOf_le_eq (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ))
    (hp : p ∈ Ioo (0:ℝ) 1) :
    standard ℕ {z | energy w z ≤ ENNReal.ofReal (cutoff w p)} = ENNReal.ofReal p := by
  rw [← cutoff_eq h₀ hw hp]
  apply measure_congr
  filter_upwards [ae_energy_ne_top hw] with z hz
  exact ENNReal.le_ofReal_iff_toReal_le hz (cutoff_pos h₀ hw hp).le

theorem lt_cutoff (hw : Summable fun i => (w i:ℝ)) (hp : p ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : 0 ≤ x)
    (h : standard ℕ {z | energy w z ≤ ENNReal.ofReal x} < ENNReal.ofReal p) :
    x < cutoff w p := by
  by_contra! ht
  have he := (cutoff_le_iff_le_measureReal_standard w hp x).mp ht
  rw [measureReal_def,← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  refine h.not_ge (he.trans (measure_mono_ae ?_))
  filter_upwards [ae_energy_ne_top hw] with z hz h₁
  exact (ENNReal.le_ofReal_iff_toReal_le hz hx).mpr h₁

end NonparametricBayes.AdaptiveCredibleBall
