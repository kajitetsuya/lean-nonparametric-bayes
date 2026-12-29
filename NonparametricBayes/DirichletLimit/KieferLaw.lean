/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

/-! # Continuous Kiefer processes on all nonnegative times
Ray and van der Vaart, EJS 15 (2021), Theorem 3, pp. 2228–2229. Use compactified time for a sheet pinned on every edge.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

abbrev UnitTime := Icc (0:ℝ) 1

def kernel (x y : ℝ) := min x y-x*y

variable {Ω : Type*} [MeasurableSpace Ω]

def ContinuousKiefer (P : Measure Ω) (K : UnitTime × ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ p, Measurable (K p)) ∧ (∀ ω, Continuous fun p => K p ω) ∧
  (∀ ω t, K (0,t) ω = 0 ∧ K (1,t) ω = 0) ∧ (∀ ω s, K (s,0) ω = 0) ∧
  IsGaussianProcess K P ∧ (∀ p, P[K p] = 0) ∧
  ∀ p q, cov[K p,K q;P] = kernel p.1 q.1 * min (p.2:ℝ) q.2

def clock (r : ℝ≥0) : UnitTime := ⟨r/(1+(r:ℝ)),
  by exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩⟩

theorem clock_continuous : Continuous clock := by
  unfold clock
  exact Continuous.subtype_mk (NNReal.continuous_coe.div
    (continuous_const.add NNReal.continuous_coe) (fun x => show 1+(x:ℝ) ≠ 0 by positivity)) _

theorem clock_mono : Monotone (fun r : ℝ≥0 => (clock r : ℝ)) := by
  intro r s h
  change (r:ℝ)/(1+r) ≤ (s:ℝ)/(1+s)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (r:ℝ) ≤ s from h]

theorem clock_covariance_eq (r s : ℝ≥0) :
    (1+(r:ℝ))*(1+(s:ℝ))*kernel (clock r) (clock s) = min (r:ℝ) s := by
  unfold kernel
  rcases le_total r s with h|h
  · rw [min_eq_left (clock_mono h), min_eq_left (show (r:ℝ) ≤ s from h)]
    change (1+(r:ℝ))*(1+(s:ℝ))*(r/(1+(r:ℝ))-r/(1+(r:ℝ))*(s/(1+(s:ℝ)))) = _
    field_simp
    ring
  rw [min_eq_right (clock_mono h), min_eq_right (show (s:ℝ) ≤ r from h)]
  change (1+(r:ℝ))*(1+(s:ℝ))*(s/(1+(s:ℝ))-r/(1+(r:ℝ))*(s/(1+(s:ℝ)))) = _
  field_simp
  ring

end NonparametricBayes.KieferCoupling
