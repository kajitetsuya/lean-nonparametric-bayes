/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CompatibleRisk
public import Mathlib.Probability.Distributions.Geometric

/-! # One fixed geometric prior on the basis elements
Rosa, arXiv:2512.20503v1, Theorem 3. A single unobserved component in a shorter prefix
can outweigh the whole tail. The prior is independent of n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open scoped Topology

def half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
/-- The geometric prior on the basis index with success probability one half. -/
def prior := geometricMeasure half

theorem isProbabilityMeasure_prior : IsProbabilityMeasure prior := by unfold prior;infer_instance
attribute [local instance] isProbabilityMeasure_prior

theorem measure_prior_singleton_eq (j : ℕ) : prior {j} = ENNReal.ofReal ((1/2:ℝ)^(j+1)) := by
  rw [prior,geometricMeasure_singleton (show half ≠ 0 by
    intro h
    have h' := congrArg (fun r : unitInterval => (r:ℝ)) h
    norm_num [half] at h')]
  norm_num [half,pow_succ]

theorem measure_prior_singleton_ne_zero (j : ℕ) : prior {j} ≠ 0 := by
  rw [measure_prior_singleton_eq]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem prior_tail_eq (k : ℕ) : prior (Ici k) = ENNReal.ofReal ((1/2:ℝ)^k) := by
  induction k with
  | zero => simp [show Ici (0:ℕ) = univ by ext;simp]
  | succ k ih =>
    have h : ({k} : Set ℕ) ∪ Ici (k+1) = Ici k := by
      ext i
      simp only [mem_union,mem_singleton_iff,mem_Ici];omega
    have hd : Disjoint ({k} : Set ℕ) (Ici (k+1)) :=
      disjoint_left.mpr fun _ hi hj => by
        rw [mem_singleton_iff] at hi
        rw [mem_Ici] at hj
        omega
    rw [← h,measure_union hd measurableSet_Ici,measure_prior_singleton_eq] at ih
    have hi := congrArg ENNReal.toReal ih
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),pow_succ] at hi
    rw [← ENNReal.ofReal_toReal (measure_ne_top prior _),pow_succ]
    congr 1
    linarith

theorem prefix_price_le {t : ℕ} (i : Fin t) :
    prior (Ici (100*t)) ≤ ENNReal.ofReal ((1/2:ℝ)^t)*prior {slot i} := by
  rw [prior_tail_eq,measure_prior_singleton_eq,← ENNReal.ofReal_mul (by positivity),← pow_add]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold slot;omega)

theorem tendsto_price_vanish :
    Tendsto (fun n => (level n:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^level n)) atTop (𝓝 0) := by
  have hh := ((tendsto_pow_const_mul_const_pow_of_lt_one (k := 1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))).comp tendsto_level
  have h := ENNReal.tendsto_ofReal hh
  rw [ENNReal.ofReal_zero] at h
  refine h.congr ?_
  intro n
  simp only [Function.comp_apply,pow_one,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end NonparametricBayes.UnseenBasis
