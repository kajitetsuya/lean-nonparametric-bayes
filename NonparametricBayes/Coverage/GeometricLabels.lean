/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A slowly decaying fixed hyperprior
Rousseau and Szabó, arXiv:1609.05067v4, Condition H, PDF p. 8 and Theorem 1, pp. 11–12. The Lean label j denotes the paper's k=j+1. At the displayed cutoff, one omitted label outweighs an ordinary evidence of order n^(-1/4).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

def success : unitInterval :=
  ⟨1-exp (-(1/32)),sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)),
    sub_le_self _ (exp_pos _).le⟩

theorem success_pos : 0 < (success:ℝ) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

theorem success_ne : success ≠ 0 := by
  intro he
  have h := success_pos
  rw [he] at h
  exact lt_irrefl _ h

def labels := geometricMeasure success

theorem isProbabilityMeasure_labels : IsProbabilityMeasure labels := by unfold labels;infer_instance
attribute [instance] isProbabilityMeasure_labels

theorem measure_labels_singleton_eq (j : ℕ) :
    labels {j} = ENNReal.ofReal (exp (-(j:ℝ)/32)*(success:ℝ)) := by
  rw [labels,geometricMeasure_singleton success_ne]
  have h : 1-(success:ℝ) = exp (-(1/32)) := sub_sub_cancel _ _
  rw [h,← exp_natCast_mul,show (j:ℝ)*(-(1/32)) = -(j:ℝ)/32 by ring]

theorem le_label (j : ℕ) :
    ENNReal.ofReal (exp (-((j:ℝ)+1)*log (j+1))*(success:ℝ)) ≤ labels {j} := by
  rw [measure_labels_singleton_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) success_pos.le)
  by_cases h : j = 0
  · simp [h]
  have hx : (2:ℝ) ≤ j+1 := by exact_mod_cast (show 2 ≤ j+1 by omega)
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at ht
  have hl : 1/2 ≤ log (j+1) := by linarith [log_le_log zero_lt_two hx]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem measure_labels_singleton_le (j : ℕ) :
    labels {j} ≤ ENNReal.ofReal (exp (1/32)*exp (-((j:ℝ)+1)/32)) := by
  rw [measure_labels_singleton_eq,← exp_add,show 1/32 + -((j:ℝ)+1)/32 = -(j:ℝ)/32 by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (exp_pos _).le success.property.2)

def firstOmitted (n : ℝ) := ⌊4*log n⌋₊

theorem log_lt_firstOmitted (n : ℝ) : 4*log n < (firstOmitted n:ℝ)+1 :=
  Nat.lt_floor_add_one _

theorem le_omitted_mass {n : ℝ} (hn : 1 ≤ n) :
    ENNReal.ofReal (n^(-(1/8):ℝ)*(success:ℝ)) ≤ labels {firstOmitted n} := by
  rw [measure_labels_singleton_eq,rpow_def_of_pos (zero_lt_one.trans_le hn)]
  have hh : (firstOmitted n:ℝ) ≤ 4*log n := Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg hn))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith)) success_pos.le)

end NonparametricBayes.SieveCoverage
