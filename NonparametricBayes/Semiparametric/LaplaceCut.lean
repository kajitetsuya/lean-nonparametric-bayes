/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF

/-! # A continuity theorem for real Laplace transforms
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. The transform is extended-valued, so lack of integrability cannot be confused with a zero integral.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology BoundedContinuousFunction

def expo (t x : ℝ) := ENNReal.ofReal (exp (t*x))

def laplace (P : ProbabilityMeasure ℝ) (t : ℝ) := ∫⁻ x, expo t x ∂(P : Measure ℝ)

theorem expo_measurable (t : ℝ) : Measurable (expo t) := by unfold expo;fun_prop

def cap (t : ℝ) (N : ℕ) (x : ℝ) := (min (exp (t*x)) (N:ℝ)).toNNReal

theorem cap_le (t : ℝ) (N : ℕ) (x : ℝ) : (cap t N x:ℝ) ≤ N := by
  rw [cap,Real.coe_toNNReal _ (by positivity)]
  exact min_le_right _ _

def test (t : ℝ) (N : ℕ) : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound ⟨cap t N,by unfold cap;fun_prop⟩ N (by
    intro x y
    change dist (cap t N x) (cap t N y) ≤ _
    rw [NNReal.dist_eq,abs_le]
    constructor <;> linarith [cap_le t N x,cap_le t N y,(cap t N x).coe_nonneg,
      (cap t N y).coe_nonneg])

theorem test_eq (t : ℝ) (N : ℕ) (x : ℝ) :
    (test t N x:ℝ≥0∞) = min (expo t x) (N:ℝ≥0∞) := by
  change ENNReal.ofReal (min (exp (t*x)) (N:ℝ)) = _
  have hm : Monotone ENNReal.ofReal := fun _ _ h => ENNReal.ofReal_le_ofReal h
  rw [hm.map_min,ENNReal.ofReal_natCast]
  rfl

def truncated (P : ProbabilityMeasure ℝ) (t : ℝ) (N : ℕ) :=
  ∫⁻ x, min (expo t x) (N:ℝ≥0∞) ∂(P : Measure ℝ)

theorem tendsto_truncated {A : Type*} {l : Filter A} {P : A → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (h : Tendsto P l (𝓝 Q)) (t : ℝ) (N : ℕ) :
    Tendsto (fun i => truncated (P i) t N) l (𝓝 (truncated Q t N)) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h (test t N)
  simp_rw [test_eq] at hh
  exact hh

theorem truncated_le (P : ProbabilityMeasure ℝ) (t : ℝ) (N : ℕ) :
    truncated P t N ≤ laplace P t :=
  lintegral_mono fun _ => min_le_left _ _

theorem laplace_le {P : ProbabilityMeasure ℝ} {t : ℝ} {b : ℝ≥0∞}
    (h : ∀ N, truncated P t N ≤ b) : laplace P t ≤ b := by
  have he (x : ℝ) : expo t x ≤ ⨆ N : ℕ, min (expo t x) (N:ℝ≥0∞) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (exp (t*x))
    refine le_iSup_of_le N (le_min le_rfl ?_)
    simpa only [expo,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN.le
  refine (lintegral_mono he).trans ?_
  rw [lintegral_iSup (fun _ => (expo_measurable t).min measurable_const)
    (fun i j hij _ => min_le_min le_rfl (Nat.cast_le.mpr hij))]
  exact iSup_le h

end NonparametricBayes.FractionalPosterior
