/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreEnvelope

/-! # Uniformly convergent paired score and objective
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6 and (A.1), p. 35. Three conditions on the realized data suffice simultaneously over the entire nonnegative half-line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology

def baseline (k : Seq) (n : ℝ) (y : Seq) (i : ℕ) :=
  amplitude k n i*((n*y i^2-1)/2)

def tangent (k : Seq) (n : ℝ) (y : Seq) (i : ℕ) :=
  log (freq i)*amplitude k n i*(1-n*y i^2)

def regularData (k : Seq) (n : ℝ) (y : Seq) :=
  Summable (scoreCost k n y) ∧ (∃ b, sumsTo (baseline k n y) b) ∧
    ∃ b, sumsTo (tangent k n y) b

variable {k y : Seq} {n : ℝ}

theorem sq_odds_le_scoreCost (k y : Seq) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (i : ℕ)
    {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ 1+log (freq i)) :
    d*(odds k n a i^2*(1+2*(n*y i^2))) ≤ scoreCost k n y i := by
  obtain ⟨hl,hu⟩ := odds_nonneg_and_odds_le_amplitude k hn ha i
  rw [scoreCost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hh (pow_le_pow_left₀ hl hu 2)
    (sq_nonneg _) (hd.trans hh)) (by positivity)

theorem tendstoUniformlyOn_uniform (hn : 0 < n) (hy : regularData k n y) :
    TendstoUniformlyOn (fun N a => prefixSum (criterion k n y a) N)
      (objectiveValue k n y) atTop (Ici 0) := by
  obtain ⟨hc,⟨b,hb⟩,_⟩ := hy
  refine tendstoUniformlyOn_power_series hb hc ?_
  intro a ha i
  have hh :=
      error_le (odds_nonneg_and_odds_le_amplitude k hn ha i).1 (show 0 ≤ n*y i^2 by positivity)
  have he : damp a i*baseline k n y i = odds k n a i*((n*y i^2-1)/2) := by
    unfold baseline odds;ring
  rw [criterion,he]
  exact hh.trans ((one_mul _).symm.le.trans (sq_odds_le_scoreCost k y hn ha i zero_le_one
    (le_add_of_nonneg_right (log_nonneg (freq_ge i)))))

theorem tendstoUniformlyOn_score_uniform (hn : 0 < n) (hy : regularData k n y) :
    TendstoUniformlyOn (fun N a => prefixSum (slope k n y a) N)
      (score k n y) atTop (Ici 0) := by
  obtain ⟨hc,_,b,hb⟩ := hy
  refine tendstoUniformlyOn_power_series hb hc ?_
  intro a ha i
  have hh :=
      score_error_le (odds_nonneg_and_odds_le_amplitude k hn ha i).1
        (show 0 ≤ n*y i^2 by positivity)
  have he : damp a i*tangent k n y i = log (freq i)*(odds k n a i*(1-n*y i^2)) := by
    unfold tangent odds;ring
  have hl := log_nonneg (freq_ge i)
  rw [slope,he,← mul_sub,abs_mul,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left hh hl).trans
    (sq_odds_le_scoreCost k y hn ha i hl (le_add_of_nonneg_left zero_le_one))

end NonparametricBayes.AdaptiveCredibleBall
