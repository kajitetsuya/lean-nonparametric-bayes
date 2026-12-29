/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreSandwich
public import NonparametricBayes.Coverage.AdaptiveChoice

/-! # Compensating the objective for finite signal energy
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. For the direct model a derivative of the residual signal energy cancels the negative information term in the score lower bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology

/-- The singular values of the direct model, all equal to one. -/
def direct : Seq := fun _ => 1

theorem direct_mild : mild direct 0 1 := by
  refine ⟨le_rfl,le_rfl,fun i => ?_⟩
  simp [direct]

def penalty (t : Seq) (n : ℝ) (J : ℕ) (a : ℝ) :=
  ∑ i ∈ Finset.range J, (1-multiplier direct n a i)*t i^2

theorem penalty_nonneg (t : Seq) {n : ℝ} (hn : 0 < n) (J : ℕ) (a : ℝ) :
    0 ≤ penalty t n J a :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (sub_nonneg.mpr (direct_mild.multiplier_mem_Ioc_zero hn a i).2) (sq_nonneg _)

theorem hasDerivAt_penalty (t : Seq) {n : ℝ} (hn : 0 < n) (J : ℕ) (a : ℝ) :
    HasDerivAt (penalty t n J) (2/n * infoSum direct t n a J) a := by
  rw [infoSum,Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun i b => (1-multiplier direct n b i)*t i^2)
    (fun i _ => ?_)
  simp_rw [← shrink_eq direct_mild.ne_zero hn]
  convert! (((hasDerivAt_shrink direct_mild.ne_zero hn a i).const_sub 1).mul_const (t i^2)) using 1
  rw [info,logWidth,signal,mul_pow,mul_pow,sq_sqrt hn.le]
  simp only [direct,one_pow,mul_one]
  field_simp

theorem information_prefix_le (t : Seq) {J : ℕ} (ht : ∀ i ≥ J, t i = 0)
    (n a : ℝ) (hn : 0 < n) (m : ℕ) :
    infoSum direct t n a m ≤ infoSum direct t n a J := by
  rcases le_total m J with h|h
  · exact info_mono direct_mild hn t a h
  unfold infoSum
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have he : ∑ i ∈ Finset.Ico J m, info direct t n a i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [info,signal,ht i (Finset.mem_Ico.mp hi).1]
  rw [he,add_zero]

end NonparametricBayes.AdaptiveCredibleBall
