/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.UniformScoreEvent
public import NonparametricBayes.Coverage.SignalBrackets
public import NonparametricBayes.Coverage.SpeedEnergy

/-! # One uniform probability estimate for a random score bracket
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12 and proof pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. The bound holds uniformly in every deterministic sequence of signals and does not use a grid of parameter values.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology

def noisy (k : Seq) (n p : ℝ) (u : Bool) (y : Seq) (m : ℕ) (a : ℝ) :=
  fluctuation u y (unitWeight k n p a) m

def noisyDeriv (k : Seq) (n p : ℝ) (u : Bool) (y : Seq) (m : ℕ) (a : ℝ) :=
  fluctuation u y (speed k n p a) m

def deviation (B n p A : ℝ) := ENNReal.ofReal (√(38*(budget B n/effective A p n)))

def errorProb (B n p A ε : ℝ) :=
  (deviation B n p A+deviation B n p A*ENNReal.ofReal A)/ENNReal.ofReal ε

variable {k : Seq} {n p B A : ℝ}

theorem hasDerivAt_noisy (h : mild k p B) (hn : 1 ≤ n)
    (u : Bool) (y : Seq) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (z : Seq) :
    HasDerivAt (fun t => noisy k n p u y m t z) (noisyDeriv k n p u y m a z) a := by
  unfold noisy noisyDeriv fluctuation
  exact HasDerivAt.fun_sum (A := fun i t => unitWeight k n p t i*bracket u (y i) (z i))
    fun i _ => (hasDerivAt_unitWeight h.ne_zero (zero_lt_one.trans_le hn) ha h.1 i).mul_const _

theorem continuousOn_noisyDeriv (h : mild k p B) (hn : 1 ≤ n)
    (u : Bool) (y : Seq) (m : ℕ) (z : Seq) :
    ContinuousOn (fun a => noisyDeriv k n p u y m a z) (Icc (0:ℝ) A) := by
  unfold noisyDeriv fluctuation
  refine continuousOn_finsetSum _ (fun i _ a ha => ?_)
  exact ((continuousAt_speed h.ne_zero (zero_lt_one.trans_le hn) ha.1 h.1 i).mul_const
    (bracket u (y i) (z i))).continuousWithinAt

theorem weight_measurable (k : Seq) (n p : ℝ) (i : ℕ) :
    Measurable (fun a => speed k n p a i) := by
  unfold speed velocity unitWeight logWidth width shrink odds damp degree effective
  fun_prop

theorem noisy_measurable (k : Seq) (n p : ℝ) (u : Bool) (y : Seq) (m : ℕ) :
    Measurable (Function.uncurry (noisyDeriv k n p u y m)) := by
  change Measurable fun z : ℝ × Seq => ∑ i ∈ Finset.range m,
    speed k n p z.1 i*bracket u (y i) (z.2 i)
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((weight_measurable k n p i).comp measurable_fst).mul
    (show Measurable (fun z : ℝ × Seq => bracket u (y i) (z.2 i)) by
      unfold bracket quadraticNoise;fun_prop)

theorem measure_standard_le_errorProb (h : mild k p B) (hn : 1 ≤ n) (hA : 0 ≤ A)
    (u : Bool) (y : Seq) {ε : ℝ} (he : 0 < ε) :
    standard ℕ (smallPaths (noisy k n p u y) A ε)ᶜ ≤ errorProb B n p A ε := by
  refine uniform_score_event_le (D := noisyDeriv k n p u y) (u := deviation B n p A)
    (v := deviation B n p A) ?_ (noisy_measurable k n p u y)
    (fun j _ ht => hasDerivAt_noisy h hn u y j ht.1) (continuousOn_noisyDeriv h hn u y)
    ?_ ?_ he
  · intro m
    unfold noisy fluctuation bracket quadraticNoise
    fun_prop
  · exact fun m => lintegral_standard_le_ofReal_sqrt u y (sum_le h hn ⟨le_rfl,hA⟩
      (fun i => (speed_bound h hn le_rfl i).1) m)
  exact fun m _ ht => lintegral_standard_le_ofReal_sqrt u y (sum_le h hn ht
    (fun i => (speed_bound h hn ht.1 i).2) m)

end NonparametricBayes.AdaptiveCredibleBall
