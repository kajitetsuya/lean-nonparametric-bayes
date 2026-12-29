/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.NormalDilation

/-! # Small-ball comparisons in all finite dimensions
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 6–7, (9)
and (14). A single one-dimensional probability suffices to
control the lower and upper costs in the growing grids.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_standardRows

def normalUnitMass := (gaussianReal 0 1).real (Icc (-1) 1)

theorem normalUnitMass_mem_Ioo_zero : normalUnitMass ∈ Ioo (0:ℝ) 1 := by
  let γ := gaussianReal 0 1
  have h (a b : ℝ) (ha : a < b) : 0 < γ.real (Ioo a b) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro he
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' hv
  constructor
  · exact (h (-1) 1 (by norm_num)).trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Ioo_subset_Icc_self))
  have hp : 0 < γ.real (Icc (-1) 1)ᶜ := by
    refine (h 1 2 one_lt_two).trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    exact fun x hx hh => hx.1.not_ge hh.2
  rw [measureReal_compl measurableSet_Icc,probReal_univ] at hp
  exact sub_pos.mp hp

theorem measureReal_standardRows_eq_normalUnitMass_pow (J : Type*) [Fintype J] :
    (standardRows J).real (univ.pi (fun _ => Icc (-1) 1)) =
      normalUnitMass ^ Fintype.card J := by
  rw [measureReal_def,standardRows,normalProduct,Measure.pi_pi,
    Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow]
  rfl

theorem euclideanMass_le_normalUnitMass_pow (J : Type*) [Fintype J] {r : ℝ} (hr : r ≤ 1) :
    euclideanMass J r ≤ normalUnitMass ^ Fintype.card J := by
  rw [← measureReal_standardRows_eq_normalUnitMass_pow]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro z hz i _
  have hh : |z i| ≤ √(rowEnergy z) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (z i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact abs_le.mp (hh.trans (le_trans hz hr))

theorem normalUnitMass_pow_le_euclideanMass (J : Type*) [Fintype J] :
    normalUnitMass ^ Fintype.card J ≤ euclideanMass J (Fintype.card J) := by
  rw [← measureReal_standardRows_eq_normalUnitMass_pow]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro z hz
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hh (i : J) : (z i)^2 ≤ 1 := by
    have hu : |z i| ≤ 1 := abs_le.mpr (hz i (mem_univ i))
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have he : rowEnergy z ≤ Fintype.card J := by
    simpa [rowEnergy] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  exact he.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card J))

theorem card_mul_normalUnitMass_le_euclideanMass (J : Type*) [Fintype J] [Nonempty J]
    {r : ℝ} (hr : 0 < r) (hu : r ≤ Fintype.card J) :
    (r/Fintype.card J * normalUnitMass)^Fintype.card J ≤ euclideanMass J r := by
  have hp : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := pow_mul_euclideanMass_le_euclideanMass J (div_pos hr hp) ((div_le_one hp).mpr hu)
    (Fintype.card J)
  rw [div_mul_cancel₀ _ hp.ne'] at ht
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (normalUnitMass_pow_le_euclideanMass J) (by positivity)).trans ht

theorem euclideanMass_pos (J : Type*) [Fintype J] [Nonempty J] {r : ℝ} (hr : 0 < r) :
    0 < euclideanMass J r := by
  have hp : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := normalUnitMass_mem_Ioo_zero.1
  have ht := card_mul_normalUnitMass_le_euclideanMass J (lt_min hr hp) (min_le_right _ _)
  exact lt_of_lt_of_le (by positivity) (ht.trans (euclideanMass_mono _ (min_le_left _ _)))

theorem continuousOn_euclideanMass (J : Type*) [Fintype J] [Nonempty J] :
    ContinuousOn (euclideanMass J) (Ioi 0) := by
  intro r hr
  change 0 < r at hr
  have hl : Tendsto (fun s => (min 1 (s/r))^Fintype.card J * euclideanMass J r)
      (𝓝 r) (𝓝 (euclideanMass J r)) := by
    simpa [hr.ne'] using ((((tendsto_const_nhds (x := (1:ℝ))).min
      ((show Tendsto (fun z : ℝ => z) (𝓝 r) (𝓝 r) from tendsto_id).div_const r)).pow (Fintype.card J)).mul_const
        (euclideanMass J r))
  have hu : Tendsto (fun s => (max 1 (s/r))^Fintype.card J * euclideanMass J r)
      (𝓝 r) (𝓝 (euclideanMass J r)) := by
    simpa [hr.ne'] using ((((tendsto_const_nhds (x := (1:ℝ))).max
      ((show Tendsto (fun z : ℝ => z) (𝓝 r) (𝓝 r) from tendsto_id).div_const r)).pow (Fintype.card J)).mul_const
        (euclideanMass J r))
  suffices ContinuousAt (euclideanMass J) r from this.continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [lt_mem_nhds hr] with s hs
    exact (pow_mul_euclideanMass_le_euclideanMass J (lt_min zero_lt_one (div_pos hs hr))
        (min_le_left _ _) r).trans
      (euclideanMass_mono _ ((le_div_iff₀ hr).mp (min_le_right _ _)))
  filter_upwards [lt_mem_nhds hr] with s hs
  rcases le_total s r with h|h
  · rw [max_eq_left ((div_le_one hr).mpr h),one_pow,one_mul]
    exact euclideanMass_mono _ h
  rw [max_eq_right ((one_le_div hr).mpr h),← inv_div r s]
  have hh := pow_mul_euclideanMass_le_euclideanMass J (div_pos hr hs) ((div_le_one hs).mpr h) s
  rw [div_mul_cancel₀ _ hs.ne'] at hh
  rwa [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]

end NonparametricBayes
