/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.DesignExceptions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Loss comparisons for constant truths in regression
Jeong and Ročková, arXiv:2008.06620v5, Equations (6)–(8), Theorems 2 and 4, PDF pp. 26–27 and 35.
Any normed space with a unit constant vector works, in particular
L² under a probability design law. Finite designs use the normalized
Euclidean norm, with an arbitrary convention for an empty row.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normLoss (v z : E) (w u : ℝ) := ‖z-u • v‖ + |w-1|

theorem norm_triangle {v : E} (hv : ‖v‖ = 1) (z : E) (w u t : ℝ) :
    |u-t| ≤ normLoss v z w u + normLoss v z w t := by
  have he := dist_triangle (u • v) z (t • v)
  rw [dist_comm (u • v) z,dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_smul,
    norm_smul,Real.norm_eq_abs,hv,mul_one] at he
  unfold normLoss
  linarith [abs_nonneg (w-1)]

def empirical (n : ℕ) (f : Fin n → ℝ) (w u : ℝ) :=
  if n = 0 then |u| else √((∑ i, (f i-u)^2)/n) + |w-1|

theorem empirical_triangle (n : ℕ) (f : Fin n → ℝ) (w u t : ℝ) :
    |u-t| ≤ empirical n f w u + empirical n f w t := by
  by_cases hn : n = 0
  · simp only [empirical,ite_eq_left hn];exact abs_sub _ _
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1)
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  have he (a : ℝ) : ‖z-a • v‖ = √(∑ i, (f i-a)^2) := by
    rw [← sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [z,v]
  have hv : ‖v‖ = √(n:ℝ) := by
    rw [← sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
    simp [v]
  have h := dist_triangle (u • v) z (t • v)
  rw [dist_comm (u • v) z,dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_smul,
    norm_smul,Real.norm_eq_abs,hv,he,he] at h
  have hu : 0 < √(n:ℝ) := by positivity
  rw [← le_div_iff₀ hu,add_div] at h
  simp only [empirical,ite_eq_right hn,sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  linarith [abs_nonneg (w-1)]

theorem empirical_measurable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    {f : Θ → Fin n → ℝ} {w : Θ → ℝ} (hf : Measurable f) (hw : Measurable w) (u : ℝ) :
    Measurable fun θ => empirical n (f θ) (w θ) u := by
  by_cases hn : n = 0
  · simp only [empirical,ite_eq_left hn];exact measurable_const
  simp only [empirical,ite_eq_right hn]
  fun_prop

theorem norm_measurable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace E] [BorelSpace E]
    {f : Θ → E} {w : Θ → ℝ} (hf : Measurable f) (hw : Measurable w) (v : E) (u : ℝ) :
    Measurable fun θ => normLoss v (f θ) (w θ) u := by
  unfold normLoss
  exact (((continuous_id.sub continuous_const).norm.measurable).comp hf).add
    (continuous_abs.measurable.comp (hw.sub_const 1))

end NonparametricBayes.RegressionTree
