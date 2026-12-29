/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.OrderedSeries
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Uniform convergence under a family of decreasing multipliers
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6. Partial sums of the underlying series may converge conditionally. This is needed at the endpoint of the search interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology
open WhiteNoise

variable {x t : ℕ → ℝ} {m n : ℕ} {ε b : ℝ}

def remainder (x t : ℕ → ℝ) (b : ℝ) (n : ℕ) :=
  prefixSum (fun i => t i*x i) n - t n*(prefixSum x n-b)

theorem abs_remainder_le_sub (ht : Antitone t) (hb : ∀ j ≥ m, |prefixSum x j-b| ≤ ε)
    (h : m ≤ n) : |remainder x t b n - remainder x t b m| ≤ ε*(t m-t n) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have he : remainder x t b (n+1) - remainder x t b n =
        (t n-t (n+1))*(prefixSum x (n+1)-b) := by
      simp only [remainder,prefixSum,Finset.sum_range_succ]
      ring
    have hu := abs_sub_le (remainder x t b (n+1)) (remainder x t b n) (remainder x t b m)
    have hp := sub_nonneg.mpr (ht (Nat.le_succ n))
    rw [he,abs_mul,abs_of_nonneg hp] at hu
    linarith [mul_le_mul_of_nonneg_left (hb (n+1) (by omega)) hp]

theorem abs_prefixSum_le_two_mul (ht : Antitone t) (hp : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (hb : ∀ j ≥ m, |prefixSum x j-b| ≤ ε) (h : m ≤ n) :
    |prefixSum (fun i => t i*x i) n - prefixSum (fun i => t i*x i) m| ≤ 2*ε := by
  have hh := abs_le.mp (abs_remainder_le_sub ht hb h)
  unfold remainder at hh
  have hu (j : ℕ) (hj : m ≤ j) :=
    abs_le.mp (show |t j*(prefixSum x j-b)| ≤ t j*ε by
      rw [abs_mul,abs_of_nonneg (hp j).1]
      exact mul_le_mul_of_nonneg_left (hb j hj) (hp j).1)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,(hu m le_rfl).1,(hu m le_rfl).2,
    (hu n h).1,(hu n h).2,mul_le_of_le_one_left he (hp m).2]

theorem uniformCauchySeqOn_prefixSum {X : Type*} {S : Set X} {f : X → ℕ → ℝ} (hx : sumsTo x b)
    (hf : ∀ a ∈ S, Antitone (f a)) (hp : ∀ a ∈ S, ∀ i, f a i ∈ Icc (0:ℝ) 1) :
    UniformCauchySeqOn (fun n a => prefixSum (fun i => f a i*x i) n) atTop S := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hx) (ε/3) (by positivity))
  have hh (m n : ℕ) (hm : M ≤ m) (hn : m ≤ n) (a) (ha : a ∈ S) :=
    abs_prefixSum_le_two_mul (x := x) (b := b) (hf a ha) (hp a ha)
      (show 0 ≤ ε/3 by positivity) (fun j hj => by
        simpa only [Real.dist_eq] using (hM j (hm.trans hj)).le) hn
  refine ⟨M,fun m hm n hn a ha => ?_⟩
  rw [Real.dist_eq]
  rcases le_total m n with h|h
  · rw [abs_sub_comm]
    exact (hh m n hm h a ha).trans_lt (by linarith)
  exact (hh n m hn h a ha).trans_lt (by linarith)

end NonparametricBayes.AdaptiveCredibleBall
