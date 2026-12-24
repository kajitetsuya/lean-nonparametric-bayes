/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.PairedSeries
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Differentiating the paired marginal objective
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6 and (A.1), p. 35. Uniform convergence at zero supplies continuity there, and the derivative is taken at every positive smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology
variable {k y : Seq} {n a : ℝ}

theorem odds_deriv (k : Seq) (n a : ℝ) (i : ℕ) :
    HasDerivAt (fun b => odds k n b i) (-2*log (freq i)*odds k n a i) a := by
  have hi := zero_lt_one.trans_le (freq_ge i)
  have ht := HasDerivAt.const_rpow hi ((hasDerivAt_id' a).const_mul (-2))
  convert! (ht.const_mul (amplitude k n i)) using 1
  unfold odds damp freq
  ring

theorem shrink_deriv (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    HasDerivAt (fun b => shrink (odds k n b i))
      (-2*log (freq i)*width (odds k n a i)) a := by
  have ht := odds_deriv k n a i
  have hu := odds_pos hk hn a i
  have he : 0 < 1+odds k n a i := by positivity
  convert! ht.div (ht.const_add 1) he.ne' using 1
  unfold width shrink
  field_simp
  ring

theorem criterion_deriv (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (y : Seq) (a : ℝ) (i : ℕ) :
    HasDerivAt (fun b => criterion k n y b i) (slope k n y a i) a := by
  have hu := odds_pos hk hn a i
  have hl := ((odds_deriv k n a i).const_add 1).log (by positivity)
  have he := (shrink_deriv hk hn a i).mul_const (n*y i^2)
  convert! (he.sub hl).div_const 2 using 1
  unfold slope shrink
  ring

theorem partial_deriv (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (y : Seq) (N : ℕ) (a : ℝ) :
    HasDerivAt (fun b => prefixSum (criterion k n y b) N)
      (prefixSum (slope k n y a) N) a :=
  HasDerivAt.fun_sum (A := fun i b => criterion k n y b i)
    (fun i _ => criterion_deriv hk hn y a i)

theorem score_deriv (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (hy : regularData k n y)
    (ha : 0 < a) : HasDerivAt (objectiveValue k n y) (score k n y a) a :=
  hasDerivAt_of_tendstoUniformlyOn (f := fun N b => prefixSum (criterion k n y b) N)
    isOpen_Ioi ((score_uniform hn hy).mono Ioi_subset_Ici_self)
    (.of_forall fun N b _ => partial_deriv hk hn y N b)
    (fun _ h => (value_uniform hn hy).tendsto_at (Ioi_subset_Ici_self h)) ha

theorem objective_continuous (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (hy : regularData k n y) :
    ContinuousOn (objectiveValue k n y) (Ici 0) :=
  (value_uniform hn hy).continuousOn (Eventually.of_forall fun N =>
    (continuous_iff_continuousAt.mpr (fun b => (partial_deriv hk hn y N b).continuousAt)).continuousOn).frequently

end NonparametricBayes.AdaptiveCredibleBall
