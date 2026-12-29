/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CapScale
public import NonparametricBayes.Coverage.ScoreProbability

/-! # Stochastic error for a growing search cap
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The normalized random-score error vanishes for every deterministic cap bounded by a constant times √log n. Regular variation of the cap is not required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology
variable {I : Type*} {l : Filter I} {n A : I → ℝ} {C p : ℝ}

/-- Eventually along `l`, the cap `A` lies between zero and `C * √(log n)`. -/
def allowed (l : Filter I) (n A : I → ℝ) (C : ℝ) :=
  ∀ᶠ i in l, A i ∈ Icc (0:ℝ) (C*√(log (n i)))

theorem tendsto_effective (hp : 0 ≤ p) (hc : 0 < C) (hn : Tendsto n l atTop) (ha : allowed l n A C)
    :
    Tendsto (fun i => effective (A i) p (n i)) l atTop := by
  have hk : 0 < capScale C p := by unfold capScale;positivity
  have ht := tendsto_exp_atTop.comp
    (((tendsto_sqrt_atTop.comp tendsto_log_atTop).comp hn).atTop_div_const hk)
  refine tendsto_atTop_mono' l ?_ ht
  filter_upwards [ha,hn.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1)] with i hi hu hl
  exact exp_le_effective hp hc hl hu hi

theorem tendsto_window (B : ℝ) (hp : 0 ≤ p) (hc : 0 < C)
    (hn : Tendsto n l atTop) (ha : allowed l n A C) :
    Tendsto (fun i => (1+A i)*√(38*(budget B (n i)/effective (A i) p (n i)))) l (𝓝 0) := by
  have ht := (tendsto_penalty p B C hp hc).comp hn
  have hs := ht.sqrt
  rw [sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [ha] with i hi
    exact mul_nonneg (add_nonneg zero_le_one hi.1) (sqrt_nonneg _)
  filter_upwards [ha,hn.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1)] with i hi hu hl
  apply Real.le_sqrt_of_sq_le
  have he := exp_le_effective hp hc hl hu hi
  have hb := budget_nonneg B (n i)
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num)
    (div_nonneg hb ((exp_pos _).le.trans he))),← mul_div_assoc,← mul_div_assoc,← mul_assoc]
  exact (div_le_div_of_nonneg_left (by positivity) (exp_pos _) he).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one hi.1)
        (add_le_add le_rfl hi.2) 2) (by norm_num)) hb) (exp_pos _).le)

theorem tendsto_errorProb (B : ℝ) (hp : 0 ≤ p) (hc : 0 < C)
    (hn : Tendsto n l atTop) (ha : allowed l n A C) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => errorProb B (n i) p (A i) ε) l (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal ((tendsto_window B hp hc hn ha).div_const ε)
  rw [zero_div,ENNReal.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ha] with i hi
  rw [errorProb,deviation,ENNReal.ofReal_div_of_pos he,mul_comm (1+A i),mul_add,mul_one,
    ENNReal.ofReal_add (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) hi.1),
    ENNReal.ofReal_mul (sqrt_nonneg _)]

end NonparametricBayes.AdaptiveCredibleBall
