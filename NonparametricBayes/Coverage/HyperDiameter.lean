/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.HyperBand

/-! # Large diameter under the same likelihood with a distant band
Rousseau and Szabó, arXiv:1609.05067v4, Corollary 1, PDF p. 13. Changing the exceptional projection leaves the ordinary-label assumptions unchanged. The uninflated credible ball then contains two deterministic points a fixed distance apart.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

theorem shifted_pair {E : Set Point} {Q : Measure Point} [IsProbabilityMeasure Q]
    (hE : MeasurableSet E) (h : ∀ x, ((0,x) : Point) ∉ E)
    {n p : ℝ} (hn : 4 ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) {F : Set Point}
    (hm : MeasurableSet F) (hQ : 1-p < Q.real F)
    (hf : ∀ z ∈ F, z ∈ E ∧ z.2 ∈ Ioo (0:ℝ) 1) :
    origin ∈ region Q (separation E n (1/2)) (center n) p 1 ∧
    ((0,1/4) : Point) ∈ region Q (separation E n (1/2)) (center n) p 1 ∧
    separation E n (1/2) origin (0,1/4) = 1/4 := by
  have hi : 0 < n := by linarith
  have ht : offset n ≤ 1/2 := by
    rw [offset,← one_div]
    exact one_div_le_one_div_of_le zero_lt_two
      (le_sqrt_of_sq_le (by linarith))
  have hu : 0 ≤ offset n := by unfold offset;positivity
  have hh : separation E n (1/2) (0,1/4) (center n) ≤ 1/2 := by
    simp only [separation,project,center,ite_eq_right (h _),stretch,ite_true,one_mul,abs_le]
    constructor <;> linarith
  have he := exceptional_pair_mem_region (separation_measurable hE n (1/2) (center n)) hp hm hQ
    (fun z hz => (lt_separation_and_separation_le hi (by norm_num : (0:ℝ) ≤ 1/2) h
      (hf z hz).1 (hf z hz).2).1) ((separation_eq_offset h _).trans_le ht) hh
  exact ⟨he.1,he.2,by norm_num [separation,project,origin,h,stretch]⟩

theorem eventually_exists_mem_region {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℝ in atTop, ∃ x ∈ region (hyperPosterior n) (separation (band n) n (1/2))
      (center n) p 1, ∃ y ∈ region (hyperPosterior n) (separation (band n) n (1/2))
      (center n) p 1, separation (band n) n (1/2) x y = 1/4 := by
  filter_upwards [eventually_ge_atTop 4,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_band.eventually (lt_mem_nhds (sub_lt_self 1 hp.1))] with n hn hl ht
  have hh := shifted_pair (measurableSet_band n) (zero_notMem_band hl) hn hp
    (measurableSet_band n) ht (fun _ hz => ⟨hz,hz.2⟩)
  exact ⟨origin,hh.1,(0,1/4),hh.2.1,hh.2.2⟩

end NonparametricBayes.SieveCoverage
