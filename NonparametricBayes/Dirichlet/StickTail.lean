/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.AtomicSeries

/-! # Decomposition at the first break
GV (2017), proof of Theorem 4.12, p. 72. This is a pathwise equality
of measures, including the cases of no allocation and total allocation
at the first break. No independence assumption enters the identity.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

theorem stickWeight_eq (v : ℕ → ℝ) (n : ℕ) :
    stickWeight v (n+1) = (1 - v 0) * stickWeight (fun k => v (k+1)) n := by
  unfold stickWeight stickRemainder
  rw [Finset.prod_range_succ']
  ring

theorem stickMass_eq_one {v : ℕ → ℝ} (h : v 0 ≤ 1) (n : ℕ) :
    stickMass v (n+1) = ENNReal.ofReal (1 - v 0) * stickMass (fun k => v (k+1)) n := by
  unfold stickMass
  rw [stickWeight_eq, ENNReal.ofReal_mul (sub_nonneg.mpr h)]

private theorem sum_split_factor (g t : ℕ → ℝ≥0∞) (a b : ℝ≥0∞)
    (hg : g 0 = a) (ht : ∀ i, g (i+1) = b * t i) :
    (∑' i, g i) = a + b * ∑' i, t i := by
  rw [tsum_eq_zero_add' (f := g) CompleteLattice.summable, hg]
  exact congrArg (a + ·) ((tsum_congr ht).trans ENNReal.tsum_mul_left)

theorem stickMass_zero (v : ℕ → ℝ) : stickMass v 0 = ENNReal.ofReal (v 0) := by
  unfold stickMass stickWeight stickRemainder
  rw [Finset.range_zero, Finset.prod_empty, one_mul]

theorem tsum_stickMass_mul_eq (f : ℕ → ℝ≥0∞) {v : ℕ → ℝ} (h : v 0 ≤ 1) :
    (∑' i, stickMass v i * f i) = ENNReal.ofReal (v 0) * f 0 +
      ENNReal.ofReal (1 - v 0) * ∑' i, stickMass (fun k => v (k+1)) i * f (i+1) := by
  refine sum_split_factor (fun i => stickMass v i * f i)
    (fun i => stickMass (fun k => v (k+1)) i * f (i+1)) _ _ ?_ ?_
  · exact congrArg (· * f 0) (stickMass_zero v)
  intro i
  exact (congrArg (· * f (i+1)) (stickMass_eq_one h i)).trans (mul_assoc _ _ _)

variable {X : Type*} [MeasurableSpace X]

/-- A decomposition at the first atom, including subprobability tails. -/
theorem atomicSeries_eq (x : ℕ → X) {v : ℕ → ℝ} (h : v 0 ≤ 1) :
    atomicSeries x (stickMass v) =
      ENNReal.ofReal (v 0) • Measure.dirac (x 0) +
      ENNReal.ofReal (1 - v 0) •
        atomicSeries (fun k => x (k+1)) (stickMass (fun k => v (k+1))) := by
  ext s hs
  rw [atomicSeries_apply x _ hs, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, atomicSeries_apply _ _ hs]
  exact tsum_stickMass_mul_eq (fun i => s.indicator 1 (x i)) h

/-- A law carried by countably many sampled points. This says nothing
about the mass of a singleton unless it is measurable. -/
theorem atomicSeries_compl_range {I : Type*} (x : I → X) (w : I → ℝ≥0∞)
    (hr : MeasurableSet (range x)) :
    atomicSeries x w (range x)ᶜ = 0 := by
  rw [atomicSeries_apply x w hr.compl]
  exact tsum_eq_zero_iff.mpr fun i => by simp [mem_range_self i]

theorem seriesDraw_compl_range {I : Type*} [Countable I] [MeasurableSingletonClass X]
    (x : I → X) (w : I → ℝ≥0∞) (i : I) :
    (seriesDraw x w i : Measure X) (range x)ᶜ = 0 := by
  have hr := (countable_range x).measurableSet
  by_cases he : (∑' j, w j) = 1
  · rw [seriesDraw_coe x i he, atomicSeries_compl_range x w hr]
  simp [seriesDraw, he, mem_range_self i]

end NonparametricBayes
