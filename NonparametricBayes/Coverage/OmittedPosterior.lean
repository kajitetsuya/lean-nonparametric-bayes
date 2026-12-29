/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LabelProduct

/-! # The omitted labels capture the hierarchical posterior
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. Under the ordinary truth the total retained evidence is of smaller order than the evidence of the first omitted label.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

/-- The hierarchical posterior on labels and coordinates at precision `n`, for the segment weight.
-/
def hyperPosterior (n : ℝ) := weightedUpdate productPrior (segmentWeight n) productPrior

theorem isProbabilityMeasure_hyperPosterior (n : ℝ) : IsProbabilityMeasure (hyperPosterior n) := by
  unfold hyperPosterior;infer_instance
attribute [instance] isProbabilityMeasure_hyperPosterior

theorem lintegral_restrict_productPrior_mem_Ioo_zero {n : ℝ} (hn : 1 ≤ n) :
    (∫⁻ z in exceptional n, segmentWeight n z ∂productPrior) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  rw [lintegral_restrict_productPrior_eq]
  refine ⟨?_,measure_lt_top _ _⟩
  have hp := zero_lt_one.trans_le hn
  have hq := success_pos
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity :
    0 < n^(-(1/8):ℝ)*(success:ℝ))) ((le_omitted_mass hn).trans
      (measure_mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl))))

theorem relative_cost_le {n : ℝ} (hn : 1 ≤ n) :
    (∫⁻ z in (exceptional n)ᶜ, segmentWeight n z ∂productPrior) /
      (∫⁻ z in exceptional n, segmentWeight n z ∂productPrior) ≤
      ENNReal.ofReal ((2/(success:ℝ))*n^(-(1/8):ℝ)) := by
  rw [lintegral_restrict_productPrior_eq]
  have hp := zero_lt_one.trans_le hn
  have hq := success_pos
  have hl := (le_omitted_mass hn).trans
    (measure_mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)))
  refine (ENNReal.div_le_div_right (retained_part_le hn) _).trans
    ((ENNReal.div_le_div_left hl _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  have he : n^(-(1/4):ℝ) = (n^(-(1/8):ℝ))^2 := by
    rw [← rpow_mul_natCast hp.le];norm_num
  rw [he]
  congr 1
  field_simp

theorem tendsto_omitted :
    Tendsto (fun n => (hyperPosterior n).real (exceptional n)) atTop (𝓝 1) := by
  have ht := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop
    (by norm_num : (0:ℝ) < 1/8)).const_mul (2/(success:ℝ)))
  rw [mul_zero,ENNReal.ofReal_zero] at ht
  refine tendsto_measureReal_weightedUpdate (ρ := fun _ => productPrior)
      (F := fun _ => productPrior)
    (E := exceptional) (w := segmentWeight) ht ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
  exact ⟨measurableSet_exceptional n,lintegral_restrict_productPrior_mem_Ioo_zero hn,
      (retained_part_le hn).trans_lt
    ENNReal.ofReal_lt_top,relative_cost_le hn⟩

end NonparametricBayes.SieveCoverage
