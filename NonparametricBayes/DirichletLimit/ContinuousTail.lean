/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PosteriorRamps
public import NonparametricBayes.DirichletLimit.PermutationLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Limits of cdf suprema from a common balanced-walk limit
GV (2017), Corollary 12.4, p. 365. Only the reference comparison requires
a no-tie hypothesis. Compare the full sequence of posterior
laws with an even subsequence of permutation laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk
open scoped Topology

theorem continuousAt_kolmogorov {x : ℝ} (hx : 0 < x) : ContinuousAt kolmogorov x := by
  have he (j) : Tendsto (fun t => alternatingTerm t j) (𝓝 x) (𝓝 (alternatingTerm x j)) :=
    (show Continuous (fun t => alternatingTerm t j) by
      unfold alternatingTerm gaussianTerm;fun_prop).continuousAt
  have hs := (series_summable (half_pos hx)).norm
  have hu : ∀ᶠ t in 𝓝 x, ∀ j, ‖alternatingTerm t j‖ ≤ ‖alternatingTerm (x/2) j‖ := by
    filter_upwards [le_mem_nhds (half_lt_self hx)] with t ht j
    simp only [alternatingTerm,gaussianTerm,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,one_mul,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (half_pos hx).le ht 2)
      (by exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  exact (tendsto_tsum_of_dominated_convergence hs he hu).const_mul 2

theorem continuousAt_tail (two : Bool) {x : ℝ} (hx : 0 < x) : ContinuousAt (tail two) x := by
  cases two
  · exact (show Continuous (fun x : ℝ => exp (-2*x^2)) by fun_prop).continuousAt
  exact continuousAt_kolmogorov hx

theorem tendsto_cdfTail {I : Type*} {c : ℝ → I} {f : I → ℝ → ℝ}
    {α : Measure ℝ} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D)
    (hc : ∀ t, f (c t) = (Iic t).indicator 1) {x : ∀ n, Fin n → ℝ}
    {R : ℕ → Measure (ProbabilityMeasure ℝ)} [∀ n, IsProbabilityMeasure (R n)]
    (hq : ∀ n, IsDirichletProcess (α + ∑ j, Measure.dirac (x n j)) (R n))
    {target : ((I → ℝ) → ℝ) → ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Brackets α D (x n) f (R n) target ε)
    (two : Bool) (hx : ∀ᶠ m in atTop, Function.Injective (x (2*m)))
    (hp : RampLimits (fun m => averageHit (x (2*m)) two)
      (fun a d => target (rampTest c two a d))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => cdfTail (R n) n two t) atTop (𝓝 (tail two t)) :=
  tendsto_common_ramps (rampLimits_cdfTail h hc hq hb two) hp (fun _ hv =>
    tendsto_averageHit _ hx two hv) ht (continuousAt_tail _ ht)

end NonparametricBayes.BridgeLimit
