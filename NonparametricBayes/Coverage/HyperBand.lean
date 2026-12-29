/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentGeometry

/-! # The geometric hyperprior can put posterior probability one asymptotically on omitted labels
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. Full mass on the support of the segment prior is preserved. The ordinary part is observed with a likelihood in (0,1], and omitted labels have likelihood one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology
attribute [local instance] isProbabilityMeasure_openUniform

def band (n : ℝ) := exceptional n ∩ {z : Point | z.2 ∈ Ioo (0:ℝ) 1}

theorem measurableSet_band (n : ℝ) : MeasurableSet (band n) :=
  (measurableSet_exceptional n).inter (measurable_snd measurableSet_Ioo)

theorem lintegral_productPrior_mem_Ioo_zero {n : ℝ} (hn : 1 ≤ n) :
    (∫⁻ z, segmentWeight n z ∂productPrior) ∈ Ioo (0:ℝ≥0∞) ∞ :=
  exceptional_normalizer_mem_Ioo (measurableSet_exceptional n)
      (lintegral_restrict_productPrior_mem_Ioo_zero hn)
    ((retained_part_le hn).trans_lt ENNReal.ofReal_lt_top)

theorem tendsto_band : Tendsto (fun n => (hyperPosterior n).real (band n)) atTop (𝓝 1) := by
  refine tendsto_omitted.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : ∀ᵐ z ∂productPrior, z.2 ∈ Ioo (0:ℝ) 1 :=
    (measurePreserving_snd (μ := labels) (ν := openUniform)).quasiMeasurePreserving.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo)
  have hh : hyperPosterior n ≪ productPrior :=
      absolutelyContinuous_weightedUpdate (lintegral_productPrior_mem_Ioo_zero hn)
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hh.ae_le he] with z hz
  exact (show z ∈ exceptional n ↔ z ∈ band n from
    ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩)

theorem zero_notMem_exceptional {n : ℝ} (hn : 1 ≤ log n) (x : ℝ) :
    ((0,x) : Point) ∉ exceptional n := by
  have ht : 1 ≤ firstOmitted n := Nat.le_floor (by push_cast;linarith)
  exact fun h => (Nat.not_lt_zero _ (lt_of_lt_of_le (show 0 < firstOmitted n from ht) h.1))

theorem zero_notMem_band {n : ℝ} (hn : 1 ≤ log n) (x : ℝ) :
    ((0,x) : Point) ∉ band n := fun h => zero_notMem_exceptional hn x h.1

theorem project_eq_zero (n b : ℝ) (j : ℕ) : project (band n) n b (j,0) = 0 := by
  have hh : ((j,0) : Point) ∉ band n := fun h => (lt_irrefl (0:ℝ)) h.2.1
  simp [project,hh]

theorem eventually_origin_notMem_region {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    ∀ᶠ n : ℝ in atTop,
      origin ∉ region (hyperPosterior n) (separation (band n) n 0) (center n)
        p (L*√(log n)) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_band.eventually (lt_mem_nhds hp.2),eventually_sqrt_lt_offset L] with n hn hl ht hh
  have ha := zero_notMem_band hl
  refine notMem_region (E := band n) (b := 1/n^2)
      (separation_measurable (measurableSet_band n) _ _ _) hp
    ht.le ?_ (by positivity) ?_
  · intro z hz
    simpa using (lt_separation_and_separation_le (zero_lt_one.trans_le hn) (le_refl (0:ℝ)) ha hz
        hz.2).2
  rw [separation_eq_offset ha]
  exact hh

end NonparametricBayes.SieveCoverage
