/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Geometric overlap of unequal normal densities
GV (2017), proof of Lemma 2.7(i), pp. 20–21. Completing the square
gives the exact geometric mean as a multiple of a third normal density.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace NonparametricBayes

def normalOverlap (m n : ℝ) (v w : ℝ≥0) :=
  √(2 * √(v:ℝ) * √(w:ℝ) / ((v:ℝ)+w)) * exp (-((m-n)^2)/(4*((v:ℝ)+w)))

def precisionCenter (m n : ℝ) (v w : ℝ≥0) :=
  (w*m + v*n)/((v:ℝ)+w)

def harmonicVariance (v w : ℝ≥0) : ℝ≥0 := 2*v*w/(v+w)

variable {v w : ℝ≥0}

theorem harmonicVariance_pos (hv : v ≠ 0) (hw : w ≠ 0) :
    0 < harmonicVariance v w := by unfold harmonicVariance; positivity

theorem overlap_exponent_eq (m n x : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    -(x-m)^2/(2*(v:ℝ)) + -(x-n)^2/(2*(w:ℝ)) =
      (-((m-n)^2)/(4*((v:ℝ)+w)) + -((m-n)^2)/(4*((v:ℝ)+w))) +
      (-(x-precisionCenter m n v w)^2/(2*harmonicVariance v w : ℝ) +
        -(x-precisionCenter m n v w)^2/(2*harmonicVariance v w : ℝ)) := by
  have hp : 0 < (v:ℝ) := by positivity
  have hq : 0 < (w:ℝ) := by positivity
  unfold harmonicVariance precisionCenter
  push_cast
  field_simp
  ring

theorem overlap_constant_eq (hv : v ≠ 0) (hw : w ≠ 0) :
    (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * w))⁻¹ =
      (2 * √(v:ℝ) * √(w:ℝ) / ((v:ℝ)+w)) * ((√(2 * Real.pi * harmonicVariance v w))⁻¹)^2 := by
  have hp : 0 < (v:ℝ) := by positivity
  have hq : 0 < (w:ℝ) := by positivity
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [inv_pow,Real.sq_sqrt (by positivity),Real.sqrt_mul hπ.le,Real.sqrt_mul hπ.le,
    ← mul_inv, mul_mul_mul_comm,← sq,Real.sq_sqrt hπ.le]
  unfold harmonicVariance
  push_cast
  field_simp
  simp only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]

theorem sqrt_gaussianPDFReal_eq_normalOverlap (m n x : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    √(gaussianPDFReal m v x) * √(gaussianPDFReal n w x) =
      normalOverlap m n v w *
        gaussianPDFReal (precisionCenter m n v w) (harmonicVariance v w) x := by
  have hn : 0 ≤ normalOverlap m n v w := by unfold normalOverlap; positivity
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg hn (gaussianPDFReal_nonneg _ _ _))).mp
  rw [mul_pow,Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _),
    Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _),mul_pow,normalOverlap,mul_pow,
    Real.sq_sqrt (by positivity)]
  unfold gaussianPDFReal
  rw [mul_mul_mul_comm,overlap_constant_eq hv hw,← exp_add,overlap_exponent_eq m n x hv hw,
    exp_add, mul_pow]
  simp only [exp_add]
  ring

end NonparametricBayes
