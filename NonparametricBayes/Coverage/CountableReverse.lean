/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentLaws

/-! # Posterior existence and vanishing oracle radius
Rousseau and Szabó, arXiv:1609.05067v4, Equations (5) and (18), PDF pp. 6 and 14, Theorem 1, (15), PDF pp. 11–12, and Corollary 1, PDF p. 13. Counting measure furnishes a posterior simultaneously for all observations, including atoms of zero predictive mass. The strong numerical diameter obstruction eventually beats each prescribed multiplier.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

theorem exists_counting_reverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ Q : Kernel Y X, ∃ _ : IsMarkovKernel Q, IsPosterior P K Q := by
  let f (y : Y) (x : X) := K x {y}
  have hf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right
    fun y => K.measurable_coe (measurableSet_singleton y)
  refine ⟨updateKernel P f hf (Kernel.const Y P),inferInstance,?_⟩
  apply isPosterior_updateKernel (ν := Measure.count) hf
  filter_upwards with x
  apply Measure.ext_of_singleton
  intro y
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,Measure.count_singleton,
    mul_one]

theorem tendsto_oracleScale : Tendsto oracleScale atTop (𝓝 0) := by
  change Tendsto (fun n : ℝ => √(log n/n)) atTop (𝓝 0)
  simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt

theorem eventually_oracleScale_lt_one_div (C : ℝ) : ∀ᶠ n in atTop, C*oracleScale n < 1/4 := by
  have ht : Tendsto (fun n => C*oracleScale n) atTop (𝓝 0) := by
    simpa using tendsto_oracleScale.const_mul C
  exact ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))

def narrow (A : Set Point) (d : Point → Point → ℝ) (r : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, d x y ≤ r

theorem binary_failure {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ (hn : 1 ≤ n) (Q : Kernel Bool Point) [IsMarkovKernel Q],
      IsPosterior productPrior (binaryRow hn) Q →
      binaryRow hn origin {y | origin ∈ region (Q y) (separation (band n) n 0)
        (center n) p (L*√(log n))} = 0 ∧
      binaryRow hn origin {y | narrow (region (Q y) (separation (band n) n (1/2))
        (center n) p 1) (separation (band n) n (1/2)) (C*oracleScale n)} = 0 := by
  filter_upwards
      [eventually_origin_notMem_region hp hL,eventually_exists_mem_region hp,
        eventually_oracleScale_lt_one_div C] with n hm hd ht
  intro hn Q hQ hq
  obtain ⟨x,hx,z,hz,he⟩ := hd
  have hh : ¬ narrow (region (hyperPosterior n) (separation (band n) n (1/2))
      (center n) p 1) (separation (band n) n (1/2)) (C*oracleScale n) :=
    fun h => ht.not_ge (he.symm.trans_le (h x hx z hz))
  rw [binaryRow_origin_eq_dirac_true]
  simp [true_eq_hyperPosterior hq,hm,hh,-one_div]

theorem binary_exists {n : ℝ} (hn : 1 ≤ n) :
    ∃ Q : Kernel Bool Point, ∃ _ : IsMarkovKernel Q, IsPosterior productPrior (binaryRow hn) Q :=
  exists_counting_reverse productPrior (binaryRow hn)

end NonparametricBayes.SieveCoverage
